//! From instructions on values to code for the operand stack.
//!
//! A value that is used once, in the block that computes it, needs no local if its
//! instruction can wait until the use: then it is computed there, on the operand stack. A
//! value with more uses can still be computed at the first of them, with a `local.tee`.
//! The code of a block is made from its end, one instruction after another, each with the
//! computations of its operands in front of it. Whatever is not made yet when a computation
//! is placed will run before it, so it may be placed only if it may swap with all of that
//! which came after it:
//! - what depends on its operands alone ([`Order::Pure`]) with everything;
//! - a read of the memory with everything but writes;
//! - anything with an effect with nothing that reads, has an effect or may stop the program.
//!
//! An operand of which only the low 32 bits are needed is computed with 32-bit
//! instructions where that gives the same bits.

use super::{Arg, Code, Imm, Node, Order};
use crate::wasm::op;

/// An instruction, with values in place of locals.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Ins {
    Get(u32),
    Set(u32),
    Tee(u32),
    /// The halves of a move to a block parameter. Both vanish if the two share a local.
    MoveGet {
        from: u32,
        to: u32,
    },
    MoveSet {
        from: u32,
        to: u32,
    },
    Drop,
    I32(i32),
    I64(i64),
    F64(u64),
    /// An instruction of one byte.
    Num(u8),
    /// An instruction with this first byte and this number.
    Prefixed(u8, u32),
    Mem(u8, u32),
    /// A vector instruction.
    Simd(u32, Imm),
    Atomic(u8, u32),
    SharedSize,
    Call(u32),
    GlobalGet(u32),
    GlobalSet(u32),
    /// Stops the program if the condition holds.
    TrapIf,
    /// Copies a value to the global that belongs to its local (see `resume.rs`).
    Save(u32),
    /// Sets every local that is saved anywhere in the function from its global.
    Restore,
    /// The value is in its local from here on, since a `Restore` put it there. No code.
    Restored(u32),
}

/// The most computations nested in one another; more go through locals.
const MAX_TREE: u32 = 200;

/// What is known about values in the whole function.
pub(super) struct Uses {
    /// The number of times each is an operand.
    pub(super) total: Vec<u32>,
}

pub(super) struct Stack<'a> {
    nodes: &'a [Node],
    uses: &'a Uses,
    /// The node of this block that defines a value.
    def: &'a [u32],
    /// Uses of a value in the part of the block that is not made yet.
    left: &'a mut [u32],
    done: Vec<bool>,
    /// Every read, node with an effect, and test at or behind this position is made.
    reads: usize,
    effects: usize,
    checks: usize,
    /// The code, last instruction first.
    out: Vec<Ins>,
}

/// The code of a block with these instructions, of which the last may leave operands of the
/// block's end on the stack. `def` and `left` have an entry for each value of the function:
/// `u32::MAX` and 0, and so they are afterwards.
pub(super) fn code(nodes: &[Node], uses: &Uses, def: &mut [u32], left: &mut [u32]) -> Vec<Ins> {
    for (k, n) in nodes.iter().enumerate() {
        n.dsts.iter().for_each(|v| def[*v as usize] = k as u32);
        n.args.iter().filter_map(|a| a.value()).for_each(|v| left[v as usize] += 1);
    }
    let n = nodes.len();
    let mut s = Stack { nodes, uses, def, left, done: vec![false; n], reads: n, effects: n, checks: n, out: Vec::with_capacity(4 * n) };
    for k in (0..n).rev() {
        if s.done[k] {
            continue;
        }
        let node = &nodes[k];
        s.done[k] = true;
        match node.code {
            Code::Move => {
                let sets = s.out.len();
                node.dsts.iter().for_each(|to| s.out.push(Ins::Set(*to)));
                s.operands(node, 0);
                // Which of them only copy a local.
                let gets = sets + node.dsts.len();
                for i in gets..s.out.len() {
                    if let Ins::MoveGet { from, to } = s.out[i] {
                        let k = node.dsts.iter().position(|d| *d == to).expect("a parameter");
                        s.out[sets + k] = Ins::MoveSet { from, to };
                    }
                }
            }
            Code::Save => {
                for v in node.args.iter().filter_map(|a| a.value()) {
                    s.left[v as usize] -= 1;
                    s.out.push(Ins::Save(v));
                }
            }
            Code::Restored => node.dsts.iter().for_each(|v| s.out.push(Ins::Restored(*v))),
            _ => {
                for v in &node.dsts {
                    s.out.push(if uses.total[*v as usize] > 0 { Ins::Set(*v) } else { Ins::Drop });
                }
                s.node(k, false, 0);
            }
        }
    }
    s.out.reverse();
    let out = s.out;
    for node in nodes {
        node.dsts.iter().for_each(|v| def[*v as usize] = u32::MAX);
        node.args.iter().filter_map(|a| a.value()).for_each(|v| debug_assert_eq!(left[v as usize], 0));
    }
    out
}

impl Stack<'_> {
    /// Whether node `d` can be made now: it may swap with all nodes behind it that are not
    /// made yet.
    fn can_wait(&mut self, d: usize) -> bool {
        // Move the marks down to the last node of their kind that is still to be made.
        while self.effects > 0 && (self.done[self.effects - 1] || self.nodes[self.effects - 1].order != Order::Effect) {
            self.effects -= 1;
        }
        while self.reads > 0 && (self.done[self.reads - 1] || self.nodes[self.reads - 1].order != Order::Read) {
            self.reads -= 1;
        }
        while self.checks > 0 && (self.done[self.checks - 1] || self.nodes[self.checks - 1].order != Order::Check) {
            self.checks -= 1;
        }
        match self.nodes[d].order {
            Order::Pure => true,
            Order::Read => self.effects <= d,
            Order::Effect => self.effects == d + 1 && self.reads <= d && self.checks <= d,
            Order::Check => false,
        }
    }

    /// The node of this block that computes `v`, if this is the first use of `v` and the node
    /// can be made now.
    fn here(&mut self, v: u32, depth: u32) -> Option<usize> {
        let d = self.def[v as usize] as usize;
        let ok = self.left[v as usize] == 0 && d < self.nodes.len() && !self.done[d] && depth < MAX_TREE && self.can_wait(d);
        ok.then_some(d)
    }

    /// Node `k` with its operands, as its 32-bit form if only the low half is needed.
    fn node(&mut self, k: usize, low: bool, depth: u32) {
        let node = &self.nodes[k];
        match node.code {
            Code::Num(op::I32_WRAP_I64) => return self.low(node.args[0], depth),
            Code::Num(o) => {
                if low {
                    if let Some(o) = short(o, &node.args) {
                        self.out.push(Ins::Num(o));
                        for a in node.args.iter().rev() {
                            self.low(*a, depth);
                        }
                        return;
                    }
                    if o == op::I64_EXTEND_I32_U {
                        return self.operands(node, depth);
                    }
                    self.out.push(Ins::Num(op::I32_WRAP_I64));
                }
                self.out.push(Ins::Num(o));
            }
            // The last instruction comes first.
            Code::Both(first, second) => self.out.extend([Ins::Num(second), Ins::Num(first)]),
            Code::Prefixed(p, n) => {
                if low {
                    self.out.push(Ins::Num(op::I32_WRAP_I64));
                }
                self.out.push(Ins::Prefixed(p, n));
            }
            Code::Mem { op: o, offset } => {
                let o = match o {
                    op::I64_LOAD if low => op::I32_LOAD,
                    op::I64_LOAD8_U if low => op::I32_LOAD8_U,
                    op::I64_LOAD16_S if low => op::I32_LOAD16_S,
                    op::I64_LOAD8_S if low => op::I32_LOAD8_S,
                    op::I64_LOAD16_U if low => op::I32_LOAD16_U,
                    op::I64_LOAD32_S | op::I64_LOAD32_U if low => op::I32_LOAD,
                    o => o,
                };
                if o == op::F32_LOAD {
                    self.out.push(Ins::Num(op::F64_PROMOTE_F32));
                }
                self.out.push(Ins::Mem(o, offset));
                if o == op::F32_STORE {
                    self.out.push(Ins::Num(op::F32_DEMOTE_F64));
                }
            }
            Code::Simd(n, imm) => {
                if low {
                    self.out.push(Ins::Num(op::I32_WRAP_I64));
                }
                self.out.push(Ins::Simd(n, imm));
            }
            Code::Atomic { op, offset } => {
                if low {
                    self.out.push(Ins::Num(op::I32_WRAP_I64));
                }
                self.out.push(Ins::Atomic(op, offset));
            }
            Code::SharedSize => {
                if low {
                    self.out.push(Ins::Num(op::I32_WRAP_I64));
                }
                self.out.push(Ins::SharedSize);
            }
            Code::Call(f) => {
                if low {
                    self.out.push(Ins::Num(op::I32_WRAP_I64));
                }
                self.out.push(Ins::Call(f));
            }
            Code::GlobalGet(g) => {
                if low {
                    self.out.push(Ins::Num(op::I32_WRAP_I64));
                }
                self.out.push(Ins::GlobalGet(g));
            }
            Code::GlobalSet(g) => self.out.push(Ins::GlobalSet(g)),
            Code::TrapIf => self.out.push(Ins::TrapIf),
            Code::End => {}
            Code::Move | Code::Save | Code::Restored => unreachable!("they have no value of their own"),
        }
        self.operands(node, depth);
    }

    /// The low 32 bits of a 64-bit operand.
    fn low(&mut self, a: Arg, depth: u32) {
        let Arg::V(v) = a else {
            let Arg::I64(k) = a else { unreachable!("only 64-bit operands are cut") };
            return self.out.push(Ins::I32(k as i32));
        };
        self.left[v as usize] -= 1;
        // Of several results the one that is needed may not be on top.
        match self.here(v, depth).filter(|d| self.nodes[*d].dsts.len() == 1) {
            Some(d) if self.uses.total[v as usize] == 1 => {
                self.done[d] = true;
                self.node(d, true, depth + 1);
            }
            Some(d) => {
                self.out.push(Ins::Num(op::I32_WRAP_I64));
                self.done[d] = true;
                self.out.push(Ins::Tee(v));
                self.node(d, false, depth + 1);
            }
            None => {
                self.out.push(Ins::Num(op::I32_WRAP_I64));
                self.out.push(Ins::Get(v));
            }
        }
    }

    /// The operands of `node`, last one first.
    fn operands(&mut self, node: &Node, depth: u32) {
        let mut i = node.args.len();
        while i > 0 {
            i -= 1;
            let v = match node.args[i] {
                Arg::V(v) => v,
                Arg::I64(k) => {
                    self.out.push(Ins::I64(k));
                    continue;
                }
                Arg::I32(k) => {
                    self.out.push(Ins::I32(k));
                    continue;
                }
                Arg::F64(k) => {
                    self.out.push(Ins::F64(k));
                    continue;
                }
            };
            self.left[v as usize] -= 1;
            if let Some(d) = self.here(v, depth) {
                let dsts = &self.nodes[d].dsts;
                if dsts.len() == 1 {
                    self.done[d] = true;
                    if self.uses.total[v as usize] > 1 {
                        self.out.push(Ins::Tee(v));
                    }
                    self.node(d, false, depth + 1);
                    continue;
                }
                // All results of a call, in order, as operands next to one another.
                let k = dsts.len();
                let all = i + 1 >= k
                    && node.args[i + 1 - k..=i].iter().zip(dsts).all(|(a, d)| *a == Arg::V(*d))
                    && dsts.iter().all(|d| self.uses.total[*d as usize] == 1);
                if all {
                    dsts[..k - 1].iter().for_each(|d| self.left[*d as usize] -= 1);
                    self.done[d] = true;
                    self.node(d, false, depth + 1);
                    i -= k - 1;
                    continue;
                }
            }
            self.out.push(match node.code {
                Code::Move => Ins::MoveGet { from: v, to: node.dsts[i] },
                _ => Ins::Get(v),
            });
        }
    }
}

/// The 32-bit instruction that computes the low half of what `o` does from the low halves of
/// the operands.
fn short(o: u8, args: &[Arg]) -> Option<u8> {
    Some(match o {
        op::I64_ADD => op::I32_ADD,
        op::I64_SUB => op::I32_SUB,
        op::I64_MUL => op::I32_MUL,
        op::I64_AND => op::I32_AND,
        op::I64_OR => op::I32_OR,
        op::I64_XOR => op::I32_XOR,
        // Wasm takes the count modulo the width.
        op::I64_SHL if matches!(args[1], Arg::I64(0..=31)) => op::I32_SHL,
        _ => return None,
    })
}
