//! What a machine instruction computes, as a kind of step: so much that a step that is missing, or another one in its
//! place, shows. The graph says for each instruction which kinds have to be among the steps to its result
//! ([`Inst::steps`](crate::Inst::steps)), and the decoders which kind an instruction is.
//!
//! A set of kinds is a number with one bit for each. The width of what is computed with is a part of it.

/// Kinds of steps, and widths.
pub type Works = u128;

macro_rules! kinds {
    ($($(#[$doc:meta])* $name:ident)*) => {
        #[allow(non_camel_case_types, clippy::upper_case_acronyms)]
        enum Number { $($name),* }
        $($(#[$doc])* pub const $name: Works = 1 << Number::$name as u32;)*
        const NAMES: &[&str] = &[$(stringify!($name)),*];
    };
}

kinds! {
    ADD SUB MUL
    /// The upper half of a product, of numbers with a sign and without.
    HIGH HIGH_U
    /// A product twice as wide as what is multiplied.
    MUL_LONG
    MUL_ADD MUL_SUB
    /// The quotient and the rest, of 64 bits with a sign and of 32 without.
    DIV REM DIV_U REM_U
    AND OR XOR
    /// The same with the second operand inverted, or on x86-64 with the first one.
    AND_NOT OR_NOT XOR_NOT
    SHL SHR_U SHR_S ROT
    /// To the left by a number in a register, or to the right if it is negative.
    SHIFT_U SHIFT_S
    /// The zeros below the lowest 1, or above the highest one.
    CTZ CLZ
    /// The bits in the opposite order.
    REVERSE
    /// A part of a word, with zeros or copies of its highest bit above it.
    ZEROS SIGNS
    /// The lowest bits of a word further up, with zeros below.
    UP_U UP_S
    /// One of two, as the flags say; the second one with 1 more, inverted, or negative.
    CHOOSE CHOOSE_INC CHOOSE_INV CHOOSE_NEG
    /// 1 or 0, as the flags say.
    SET
    /// Of floats.
    FADD FSUB FMUL FDIV FMIN FMAX SQRT FABS FNEG
    /// To a float of 32 bits, and back to one of 64.
    SINGLE DOUBLE
    FROM_INT TO_INT
    /// To a whole number: the nearest, the next one below or above, or that without the fraction.
    NEAREST DOWN UP CUT
    MIN MAX MIN_U MAX_U
    /// All ones where it holds.
    EQ MORE MORE_U FEQ FLT FLE
    /// The nearest number that fits.
    ADD_SAT ADD_SAT_U SUB_SAT SUB_SAT_U
    /// Lanes of half the width: the nearest numbers that fit, with a sign and without.
    NARROW NARROW_U
    /// Another order of lanes, or copies of one; and if it is so of the lower or the upper half.
    ORDER LOWER UPPER
    TABLE BLEND
    /// The highest bits of all lanes as a number.
    MASK
    /// The sums of neighbours.
    PAIRS
    /// A constant.
    CONST
    /// No step at all: the operand as it is.
    OPERAND
}

/// The width of a number or of a lane, in bits.
pub const W8: Works = 1 << 124;
pub const W16: Works = 1 << 125;
pub const W32: Works = 1 << 126;
pub const W64: Works = 1 << 127;
const WIDTHS: Works = W8 | W16 | W32 | W64;

/// The width of so many bytes.
pub(crate) fn width(bytes: u16) -> Works {
    match bytes {
        1 => W8,
        2 => W16,
        4 => W32,
        _ => W64,
    }
}

/// Whether a step of the kind `step` is one of `wanted`. One without a width is of any.
pub(crate) fn is(step: Works, wanted: Works) -> bool {
    let (have, want) = (step & WIDTHS, wanted & WIDTHS);
    step & wanted & !WIDTHS != 0 && (have == 0 || want == 0 || have & want != 0)
}

/// For a message.
pub(crate) fn name(w: Works) -> String {
    let kinds = (0..).zip(NAMES).filter(|(k, _)| w >> k & 1 == 1).map(|(_, n)| (*n).to_string()).collect::<Vec<_>>().join(" or ");
    let widths = [(W8, 8), (W16, 16), (W32, 32), (W64, 64)].into_iter().filter(|x| w & x.0 != 0).map(|x| x.1.to_string());
    let widths = widths.collect::<Vec<_>>().join(" or ");
    if widths.is_empty() {
        kinds
    } else {
        format!("{kinds} with {widths} bits")
    }
}
