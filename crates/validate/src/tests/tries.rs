//! Code with the right operands and the right kinds of steps, which computes something else. The bytes for x86-64 come from the
//! assembler of the GNU binutils, those for ARM64 from its manual.

use super::*;
use crate::meaning::{Meaning, Real, Whole};

const OTHER: &str = "and the graph says";
const FROM_X86: [u8; 3] = [RDI, RSI, RAX];
const FROM_ARM: [u8; 3] = [0, 1, 0];

/// An instruction with this meaning. `at`: the registers of its operands, and the one of the result, of so many `words`.
fn means(arch: Arch, meaning: Meaning, at: &[u8], words: u8, text: &str) -> Result<Report, Fault> {
    let count = at.len() as Value - 1;
    let args: Vec<Value> = (0..count).collect();
    let back = if arch == Arch::Arm64 { "c0 03 5f d6" } else { "c3" };
    let c = code(ORIGIN, &[(text, true), (back, true)]);
    let i = Inst { meaning, ..inst(Does::Compute, &args, &[count]) };
    let source = Function {
        name: "means".into(),
        words: (0..=count).map(|v| if v < count || matches!(meaning, Meaning::Lanes { .. }) { words } else { 1 }).collect(),
        params: args,
        blocks: vec![block(vec![i], End::Ret(vec![Arg::Value(count)]))],
    };
    let (from, to) = (reg(&at[..count as usize]), reg(&at[count as usize..]));
    let f = simple(0, ORIGIN, &c, source, [from.clone(), to.clone()], vec![[from, to], [vec![], vec![]]]);
    check(&image(arch, &c.bytes, vec![f]))
}

fn x86(meaning: Meaning, text: &str) -> Result<Report, Fault> {
    means(Arch::X86_64, meaning, &FROM_X86, 1, text)
}

fn arm(meaning: Meaning, text: &str) -> Result<Report, Fault> {
    means(Arch::Arm64, meaning, &FROM_ARM, 1, text)
}

#[test]
fn operands_in_the_other_order_are_found() {
    // mov rax, rdi; sub rax, rsi, and with both exchanged
    x86(Meaning::Whole(Whole::Sub), "48 89 f8 48 29 f0").unwrap();
    fails(x86(Meaning::Whole(Whole::Sub), "48 89 f0 48 29 f8"), OTHER);
    // sub x0, x0, x1; sub x0, x1, x0; sdiv
    arm(Meaning::Whole(Whole::Sub), "00 00 01 cb").unwrap();
    fails(arm(Meaning::Whole(Whole::Sub), "20 00 00 cb"), OTHER);
    for rest in [false, true] {
        let divide = |zero, text: &str| arm(Meaning::Divide { rest, small: false, zero }, text);
        // sdiv x16, x0, x1; msub x0, x16, x1, x0
        let (right, wrong) = if rest { ("10 0c c1 9a 00 82 01 9b", "30 0c c0 9a 00 86 00 9b") } else { ("00 0c c1 9a", "20 0c c0 9a") };
        divide(false, right).unwrap();
        fails(divide(false, wrong), OTHER);
        // Nothing ends the program if the second one is 0.
        fails(divide(true, right), "the program has to end, and goes on");
    }
    // divsd xmm0, xmm1; movaps xmm2, xmm1; divsd xmm2, xmm0; movaps xmm0, xmm2
    let floats = |text: &str| means(Arch::X86_64, Meaning::Real(Real::Div), &[16, 17, 16], 1, text);
    floats("f2 0f 5e c1").unwrap();
    fails(floats("0f 28 d1 f2 0f 5e d0 0f 28 c2"), OTHER);
}
