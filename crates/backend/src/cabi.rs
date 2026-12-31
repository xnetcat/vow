//! How C passes values, on each system there is code for: which register or place on the stack each
//! part of an argument and of a result is in.
//!
//! - ARM64 (the procedure call standard, "AAPCS64"): the first eight integers and pointers in
//!   `x0`-`x7`, the first eight floats in `v0`-`v7`. A struct of up to four floats of one size
//!   takes a float register for each; any other one of up to 16 bytes one or two integer
//!   registers. A larger one is copied, and C gets a pointer to the copy. A struct is never split
//!   between registers and the stack.
//! - Apple's variant of it: an argument on the stack takes only the bytes it has, and those of the
//!   `...` are all on the stack, 8 bytes each.
//! - Windows on ARM64: as the standard, but the arguments of a function with `...`, also those in front of it, are words one behind the
//!   other, a float like an integer. The first eight are in `x0`-`x7` and the others on the stack, and there a struct may be split.
//! - x86-64 (the System V ABI): six integer registers and eight for floats. A struct of up to 16
//!   bytes is taken apart into words, each in a register of the one kind or the other; a larger one is on
//!   the stack itself.
//!
//! - Windows on x86-64: the first four arguments have a register each, `rcx`, `rdx`, `r8`, `r9`, or `xmm0` to `xmm3` for a float, by
//!   their place among all arguments. In front of the others on the stack are 32 bytes for the function that is called. A struct of 1, 2, 4 or 8
//!   bytes is passed as an integer, also if it consists of floats, and of any other C gets a pointer to a copy. A float of a function with
//!   `...` is in both registers of its place.
//!
//! The stubs (`a64c.rs`, `x86c.rs`) have an *image* of each argument in their frame: a number
//! extended to 8 bytes, or the struct as it is in memory with zeros up to a multiple of 8. A
//! [`Piece`] says which part of the image is where on the way.

use vow_ir::foreign::{CNumber, CValue, Foreign, Pass};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Abi {
    Arm64,
    AppleArm64,
    WindowsArm64,
    SystemV,
    Microsoft,
}

impl Abi {
    /// Whether the address of a result in memory takes the first register for integers.
    fn passes_result(self) -> bool {
        matches!(self, Abi::SystemV | Abi::Microsoft)
    }

    /// The bytes that every call has on the stack for the function that is called.
    pub(crate) fn shadow(self) -> u32 {
        if self == Abi::Microsoft {
            32
        } else {
            0
        }
    }
}

/// A place on the way: a register by its number among those that C passes in, or bytes from the
/// stack pointer at the call.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum To {
    Int(u8),
    Float(u8),
    Stack(u32),
}

/// The part of an image from `at` on that is in one place. In an integer register it is always 8 bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Piece {
    pub(crate) at: u32,
    pub(crate) bytes: u8,
    pub(crate) to: To,
}

/// How one argument is passed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Given {
    Pieces(Vec<Piece>),
    /// A pointer to the image.
    Copy(To),
}

/// How the result comes back. The registers are counted among those for results.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Back {
    Nothing,
    Pieces(Vec<Piece>),
    /// The caller has the room and passes its address: in `x8` on ARM64, and as an argument in front
    /// of all others on x86-64.
    Memory,
}

/// A call of a function of C.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Plan {
    /// One for each argument.
    pub(crate) given: Vec<Given>,
    pub(crate) back: Back,
    /// The bytes of the arguments on the stack.
    pub(crate) stack: u32,
    /// The float registers in use, which a function with `...` is told on x86-64.
    pub(crate) floats: u8,
    pub(crate) variadic: bool,
}

/// A parameter as far as passing it goes.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Shape<'a> {
    Word,
    Value(&'a CValue),
    /// The `...` begins.
    Rest,
    /// Nothing that is passed.
    Nothing,
}

/// The shape of a parameter of C.
pub(crate) fn shape(p: &Pass) -> Shape<'_> {
    match p {
        Pass::Value(v) => Shape::Value(v),
        Pass::Address | Pass::Memory | Pass::In(_) | Pass::Out(_) | Pass::InOut(_) | Pass::Is(_) | Pass::Function(_) => Shape::Word,
        Pass::Rest => Shape::Rest,
        Pass::Target => Shape::Nothing,
    }
}

/// `v` in words, each with whether all of it is floats.
fn words(v: &CValue) -> Vec<bool> {
    let word = |k: u32| v.numbers.iter().filter(|(at, _)| at / 8 == k).all(|(_, n)| n.float);
    (0..v.size.div_ceil(8)).map(word).collect()
}

/// The size of the floats that `v` consists of, if it has one to four, all of one size.
fn same_floats(v: &CValue) -> Option<u8> {
    let first = v.numbers.first()?.1;
    let same = v.numbers.iter().all(|(_, n)| *n == first);
    (first.float && same && v.numbers.len() <= 4 && v.size == u32::from(first.bytes) * v.numbers.len() as u32).then_some(first.bytes)
}

/// Whether Windows passes the struct `v` in one register.
fn like_an_integer(v: &CValue) -> bool {
    matches!(v.size, 1 | 2 | 4 | 8)
}

struct Passing {
    abi: Abi,
    ints: u8,
    floats: u8,
    stack: u32,
    /// Behind the `...`.
    rest: bool,
    /// Every argument is a word or several, as Windows has it on ARM64 for a function with `...`.
    words: bool,
}

impl Passing {
    fn max_ints(&self) -> u8 {
        match self.abi {
            Abi::SystemV => 6,
            Abi::Microsoft => 4,
            Abi::Arm64 | Abi::AppleArm64 | Abi::WindowsArm64 => 8,
        }
    }

    /// The next place of the convention of Microsoft, for a `float` or anything else in 8 bytes.
    fn place(&mut self, float: bool) -> To {
        if self.ints == 4 {
            return To::Stack(self.stacked(8, 8));
        }
        self.ints += 1;
        let at = self.ints - 1;
        if float {
            To::Float(at)
        } else {
            To::Int(at)
        }
    }

    /// `size` bytes on the stack.
    fn stacked(&mut self, size: u32, align: u32) -> u32 {
        // Only Apple packs them.
        let align = if self.abi == Abi::AppleArm64 && !self.rest { align } else { 8 };
        let at = self.stack.next_multiple_of(align);
        self.stack = at + size.next_multiple_of(align);
        at
    }

    /// Whether every argument is on the stack.
    fn all_stacked(&self) -> bool {
        self.rest && self.abi == Abi::AppleArm64
    }

    fn word(&mut self) -> To {
        if self.ints < self.max_ints() && !self.all_stacked() {
            self.ints += 1;
            return To::Int(self.ints - 1);
        }
        To::Stack(self.stacked(8, 8))
    }

    fn number(&mut self, n: CNumber) -> Piece {
        if self.abi == Abi::Microsoft {
            return Piece { at: 0, bytes: n.bytes, to: self.place(n.float) };
        }
        let float = n.float && !self.words;
        let to = if !float && self.ints < self.max_ints() && !self.all_stacked() {
            self.word()
        } else if float && self.floats < 8 && !self.all_stacked() {
            self.floats += 1;
            To::Float(self.floats - 1)
        } else {
            To::Stack(self.stacked(n.bytes.into(), n.bytes.into()))
        };
        Piece { at: 0, bytes: n.bytes, to }
    }

    /// The whole of `v` on the stack.
    fn whole(&mut self, v: &CValue, align: u32) -> Vec<Piece> {
        let at = self.stacked(v.size, align);
        (0..v.size.div_ceil(8)).map(|k| Piece { at: 8 * k, bytes: 8, to: To::Stack(at + 8 * k) }).collect()
    }

    fn structure(&mut self, v: &CValue) -> Given {
        if self.abi == Abi::Microsoft {
            let to = self.place(false);
            return if like_an_integer(v) { Given::Pieces(vec![Piece { at: 0, bytes: 8, to }]) } else { Given::Copy(to) };
        }
        if self.abi == Abi::SystemV {
            let words = words(v);
            let floats = words.iter().filter(|f| **f).count() as u8;
            let ints = words.len() as u8 - floats.min(words.len() as u8);
            if v.size > 16 || self.floats + floats > 8 || self.ints + ints > 6 {
                return Given::Pieces(self.whole(v, 8));
            }
            let mut place = |(k, float): (usize, bool)| {
                let next = if float { &mut self.floats } else { &mut self.ints };
                *next += 1;
                let to = if float { To::Float(*next - 1) } else { To::Int(*next - 1) };
                let at = 8 * k as u32;
                Piece { at, bytes: if float { (v.size - at).min(8) as u8 } else { 8 }, to }
            };
            return Given::Pieces(words.into_iter().enumerate().map(&mut place).collect());
        }
        if self.words && v.size <= 16 {
            return Given::Pieces((0..v.size.div_ceil(8)).map(|k| Piece { at: 8 * k, bytes: 8, to: self.word() }).collect());
        }
        if let Some(bytes) = same_floats(v).filter(|_| !self.words) {
            let n = v.numbers.len() as u8;
            if self.all_stacked() {
                return Given::Pieces(self.whole(v, 8));
            }
            if self.floats + n > 8 {
                // Those that follow do not get the registers that are left.
                self.floats = 8;
                let at = self.stacked(v.size, bytes.into());
                return Given::Pieces(
                    (0..u32::from(n)).map(|k| k * u32::from(bytes)).map(|k| Piece { at: k, bytes, to: To::Stack(at + k) }).collect(),
                );
            }
            let first = self.floats;
            self.floats += n;
            return Given::Pieces((0..n).map(|k| Piece { at: u32::from(k * bytes), bytes, to: To::Float(first + k) }).collect());
        }
        if v.size > 16 {
            return Given::Copy(self.word());
        }
        let n = v.size.div_ceil(8) as u8;
        if self.all_stacked() || self.ints + n > 8 {
            if !self.all_stacked() {
                self.ints = 8;
            }
            return Given::Pieces(self.whole(v, 8));
        }
        let first = self.ints;
        self.ints += n;
        Given::Pieces((0..n).map(|k| Piece { at: 8 * u32::from(k), bytes: 8, to: To::Int(first + k) }).collect())
    }
}

pub(crate) fn plan(abi: Abi, args: &[Shape], ret: Option<&CValue>) -> Plan {
    let all_words = abi == Abi::WindowsArm64 && args.iter().any(|a| matches!(a, Shape::Rest));
    let mut p = Passing { abi, ints: 0, floats: 0, stack: abi.shadow(), rest: false, words: all_words };
    let back = ret.map_or(Back::Nothing, |v| {
        if abi == Abi::Microsoft {
            let float = !v.structure && v.numbers[0].1.float;
            let to = if float { To::Float(0) } else { To::Int(0) };
            let one = Piece { at: 0, bytes: if float { v.numbers[0].1.bytes } else { 8 }, to };
            return if v.structure && !like_an_integer(v) { Back::Memory } else { Back::Pieces(vec![one]) };
        }
        let words = words(v);
        if let (true, Some(bytes)) = (abi != Abi::SystemV, same_floats(v)) {
            let one = |k: u8| Piece { at: u32::from(k * bytes), bytes, to: To::Float(k) };
            return Back::Pieces((0..v.numbers.len() as u8).map(one).collect());
        }
        if v.size > 16 {
            return Back::Memory;
        }
        let (mut ints, mut floats) = (0, 0);
        let one = |(k, float): (usize, bool)| {
            // Only x86-64 has floats left here.
            let float = float && abi == Abi::SystemV;
            let next = if float { &mut floats } else { &mut ints };
            *next += 1;
            let at = 8 * k as u32;
            Piece {
                at,
                bytes: if float { (v.size - at).min(8) as u8 } else { 8 },
                to: if float { To::Float(*next - 1) } else { To::Int(*next - 1) },
            }
        };
        Back::Pieces(words.into_iter().enumerate().map(one).collect())
    });
    if back == Back::Memory && abi.passes_result() {
        p.ints = 1;
    }
    let mut given = Vec::new();
    for a in args {
        match a {
            Shape::Rest => p.rest = true,
            Shape::Nothing => {}
            Shape::Word => {
                let to = p.word();
                given.push(Given::Pieces(vec![Piece { at: 0, bytes: 8, to }]));
            }
            Shape::Value(v) if v.structure => {
                let g = p.structure(v);
                given.push(g);
            }
            Shape::Value(v) => {
                let n = p.number(v.numbers[0].1);
                given.push(Given::Pieces(vec![n]));
            }
        }
    }
    if abi == Abi::Microsoft && p.rest {
        // The function does not know which of them are floats when it stores the four registers.
        for g in &mut given {
            if let Given::Pieces(pieces) = g {
                if let [Piece { to: To::Float(r), .. }] = pieces[..] {
                    pieces.push(Piece { at: 0, bytes: 8, to: To::Int(r) });
                }
            }
        }
    }
    Plan { given, back, stack: p.stack.next_multiple_of(8), floats: p.floats, variadic: p.rest }
}

/// The bytes of an image of `v`.
pub(crate) fn image(v: &CValue) -> u32 {
    v.size.next_multiple_of(8)
}

/// Whether every number of a call is passed as it is, and nothing comes back but a number: then the
/// stub needs no images.
pub(crate) fn only_numbers(f: &Foreign) -> bool {
    let plain = |p: &Pass| match p {
        Pass::Value(v) => !v.structure,
        Pass::Address | Pass::Is(_) | Pass::Function(_) | Pass::Rest => true,
        Pass::In(_) | Pass::Out(_) | Pass::InOut(_) | Pass::Memory | Pass::Target => false,
    };
    f.args.iter().all(plain) && f.ret.as_ref().is_none_or(|v| !v.structure)
}

/// The functions of libraries that an executable has pointers to, and the libraries.
pub(crate) struct Imports {
    /// The first one is the one that the runtime uses.
    pub(crate) libraries: Vec<String>,
    /// Each with the number of its library and its name in the file.
    pub(crate) functions: Vec<(usize, String)>,
}

impl Imports {
    /// The number of the library.
    pub(crate) fn library(&mut self, library: &str) -> usize {
        self.libraries.iter().position(|l| l == library).unwrap_or_else(|| {
            self.libraries.push(library.into());
            self.libraries.len() - 1
        })
    }

    /// The number of the pointer to `name`, which starts with `_` on macOS, in the library `library`.
    pub(crate) fn pointer(&mut self, library: &str, name: &str) -> usize {
        let l = self.library(library);
        self.functions.iter().position(|(k, n)| *k == l && n == name).unwrap_or_else(|| {
            self.functions.push((l, name.into()));
            self.functions.len() - 1
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const INT: CNumber = CNumber { bytes: 4, ..CNumber::WORD };
    const FLOAT: CNumber = CNumber::FLOAT;
    const DOUBLE: CNumber = CNumber::DOUBLE;

    fn structure(ns: &[CNumber]) -> CValue {
        let (mut at, mut align) = (0, 1);
        let numbers = ns.iter().map(|n| {
            let here = u32::next_multiple_of(at, n.bytes.into());
            at = here + u32::from(n.bytes);
            align = align.max(n.bytes.into());
            (here, *n)
        });
        let numbers = numbers.collect();
        CValue { size: at.next_multiple_of(align), align, numbers, structure: true }
    }

    fn places(p: &Plan) -> Vec<Vec<To>> {
        let of = |g: &Given| match g {
            Given::Pieces(p) => p.iter().map(|p| p.to).collect(),
            Given::Copy(to) => vec![*to],
        };
        p.given.iter().map(of).collect()
    }

    /// Structs as clang passes them (seen in what it makes of the same declarations).
    #[test]
    fn structs_are_passed_as_c_does() {
        let point = structure(&[DOUBLE, DOUBLE]);
        let mixed = structure(&[DOUBLE, INT]);
        let small = structure(&[FLOAT, FLOAT, FLOAT]);
        let large = structure(&[DOUBLE, DOUBLE, INT]);
        let args = [Shape::Value(&point), Shape::Value(&mixed), Shape::Value(&small), Shape::Value(&large), Shape::Word];
        use To::{Float, Int, Stack};
        for abi in [Abi::Arm64, Abi::AppleArm64] {
            let p = plan(abi, &args, Some(&large));
            let want = [vec![Float(0), Float(1)], vec![Int(0), Int(1)], vec![Float(2), Float(3), Float(4)], vec![Int(2)], vec![Int(3)]];
            assert_eq!(places(&p), want);
            assert_eq!((p.given[3].clone(), p.back, p.stack), (Given::Copy(Int(2)), Back::Memory, 0));
        }
        let p = plan(Abi::SystemV, &args, Some(&large));
        // The address of the result takes the first register.
        let want =
            [vec![Float(0), Float(1)], vec![Float(2), Int(1)], vec![Float(3), Float(4)], vec![Stack(0), Stack(8), Stack(16)], vec![Int(2)]];
        assert_eq!((places(&p), p.stack, p.back), (want.to_vec(), 24, Back::Memory));
        let back = |abi, v| plan(abi, &[], Some(v)).back;
        let piece = |at, bytes, to| Piece { at, bytes, to };
        assert_eq!(back(Abi::SystemV, &small), Back::Pieces(vec![piece(0, 8, Float(0)), piece(8, 4, Float(1))]));
        assert_eq!(back(Abi::Arm64, &small), Back::Pieces(vec![piece(0, 4, Float(0)), piece(4, 4, Float(1)), piece(8, 4, Float(2))]));
        assert_eq!(back(Abi::SystemV, &mixed), Back::Pieces(vec![piece(0, 8, Float(0)), piece(8, 8, Int(0))]));
        assert_eq!(back(Abi::Arm64, &mixed), Back::Pieces(vec![piece(0, 8, Int(0)), piece(8, 8, Int(1))]));
    }

    /// What clang makes for `x86_64-pc-windows-msvc`.
    #[test]
    fn windows_counts_the_places_and_not_the_registers() {
        use To::{Float, Int, Stack};
        let (int, double, float) = (CValue::number(INT), CValue::number(DOUBLE), CValue::number(FLOAT));
        let (byte, half) = (CNumber { bytes: 1, ..CNumber::WORD }, CNumber { bytes: 2, ..CNumber::WORD });
        let abi = Abi::Microsoft;
        let args = [Shape::Value(&double), Shape::Word, Shape::Value(&float), Shape::Value(&int), Shape::Value(&double), Shape::Word];
        let p = plan(abi, &args, Some(&double));
        assert_eq!(places(&p), [[Float(0)], [Int(1)], [Float(2)], [Int(3)], [Stack(32)], [Stack(40)]]);
        assert_eq!((p.stack, p.back), (48, Back::Pieces(vec![Piece { at: 0, bytes: 8, to: Float(0) }])));
        assert_eq!(plan(abi, &[], None).stack, 32);
        // By the size alone, whatever is in it.
        for (numbers, one) in [
            (vec![byte], true),
            (vec![byte, byte], true),
            (vec![byte, byte, byte], false),
            (vec![half, byte], true),
            (vec![FLOAT], true),
            (vec![byte; 5], false),
            (vec![half; 3], false),
            (vec![byte; 7], false),
            (vec![FLOAT, INT], true),
            (vec![FLOAT, FLOAT], true),
            (vec![DOUBLE], true),
            (vec![byte; 9], false),
            (vec![FLOAT; 3], false),
            (vec![DOUBLE, DOUBLE], false),
        ] {
            let v = structure(&numbers);
            let p = plan(abi, &[Shape::Value(&double), Shape::Value(&v)], Some(&v));
            let word = |to| Piece { at: 0, bytes: 8, to };
            let want = if one {
                (Given::Pieces(vec![word(Int(1))]), Back::Pieces(vec![word(Int(0))]))
            } else {
                // The address of the result is in front.
                (Given::Copy(Int(2)), Back::Memory)
            };
            assert_eq!((p.given[1].clone(), p.back), want, "{} bytes", v.size);
        }
        let large = structure(&[DOUBLE, DOUBLE]);
        let last = plan(abi, &[Shape::Word, Shape::Word, Shape::Word, Shape::Word, Shape::Value(&large)], None);
        assert_eq!(last.given[4], Given::Copy(Stack(32)));
        // Behind `...` a float is in both, and so is one in front of it.
        let p =
            plan(abi, &[Shape::Value(&double), Shape::Rest, Shape::Value(&double), Shape::Word, Shape::Word, Shape::Value(&double)], None);
        assert_eq!(places(&p), [vec![Float(0), Int(0)], vec![Float(1), Int(1)], vec![Int(2)], vec![Int(3)], vec![Stack(32)]]);
    }

    #[test]
    fn the_stack_is_packed_only_by_apple() {
        let int = CValue::number(INT);
        let nine: Vec<Shape> = (0..10).map(|_| Shape::Value(&int)).collect();
        let last = |abi| places(&plan(abi, &nine, None))[9][0];
        assert_eq!([last(Abi::AppleArm64), last(Abi::Arm64), last(Abi::SystemV)], [To::Stack(4), To::Stack(8), To::Stack(24)]);
        assert_eq!(plan(Abi::AppleArm64, &nine, None).stack, 8);
    }

    #[test]
    fn a_struct_is_not_split() {
        let pair = structure(&[CNumber::WORD, CNumber::WORD]);
        let mut args = vec![Shape::Word; 7];
        args.extend([Shape::Value(&pair), Shape::Word]);
        let last = |abi| places(&plan(abi, &args, None)).split_off(7);
        // On ARM64 the register that is left stays empty.
        assert_eq!(last(Abi::Arm64), [vec![To::Stack(0), To::Stack(8)], vec![To::Stack(16)]]);
        let args = [vec![Shape::Word; 5], vec![Shape::Value(&pair), Shape::Word]].concat();
        // On x86-64 the next one gets it.
        assert_eq!(places(&plan(Abi::SystemV, &args, None))[5..], [vec![To::Stack(0), To::Stack(8)], vec![To::Int(5)]]);
    }

    #[test]
    fn what_stands_for_the_dots() {
        let (int, double) = (CValue::number(INT), CValue::number(DOUBLE));
        let args = [Shape::Word, Shape::Rest, Shape::Value(&int), Shape::Value(&double)];
        let of = |abi| places(&plan(abi, &args, None));
        assert_eq!(of(Abi::AppleArm64), [vec![To::Int(0)], vec![To::Stack(0)], vec![To::Stack(8)]]);
        for abi in [Abi::Arm64, Abi::SystemV] {
            assert_eq!(of(abi), [vec![To::Int(0)], vec![To::Int(1)], vec![To::Float(0)]]);
        }
        let p = plan(Abi::SystemV, &args, None);
        assert_eq!((p.floats, p.variadic), (1, true));
    }

    /// The convention of Microsoft for ARM64: with `...` there are no registers for floats, and the arguments are as on a stack whose first 64 bytes
    /// are `x0` to `x7`, so a struct can be in both, and `va_arg` of clang reads it there. (A call by clang 18 leaves `x7` out for it.)
    /// Without `...` nothing differs from the standard.
    #[test]
    fn dots_on_windows_for_arm64() {
        use To::{Float, Int, Stack};
        let (int, double) = (CValue::number(INT), CValue::number(DOUBLE));
        let (floats, pair, large) = (structure(&[FLOAT; 3]), structure(&[CNumber::WORD; 2]), structure(&[DOUBLE; 3]));
        let (abi, v) = (Abi::WindowsArm64, Shape::Value);
        let args = [v(&double), v(&floats), v(&int), Shape::Rest, v(&double), v(&large), v(&pair), v(&double)];
        let p = plan(abi, &args, None);
        let want = [vec![Int(0)], vec![Int(1), Int(2)], vec![Int(3)], vec![Int(4)], vec![Int(5)], vec![Int(6), Int(7)], vec![Stack(0)]];
        assert_eq!((places(&p), p.stack), (want.to_vec(), 8));
        assert!(matches!(p.given[4], Given::Copy(_)));
        let split = plan(abi, &[v(&int), Shape::Rest, v(&pair), v(&pair), v(&pair), v(&pair)], None);
        assert_eq!((&places(&split)[4], split.stack), (&vec![Int(7), Stack(0)], 8));
        let plain = [v(&double), v(&floats), v(&int), v(&large)];
        assert_eq!(
            places(&plan(abi, &plain, None)),
            [vec![Float(0)], vec![Float(1), Float(2), Float(3)], vec![Int(0)], vec![Float(4), Float(5), Float(6)]]
        );
    }
}
