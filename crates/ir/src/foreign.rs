//! Calls of functions of C: how the arguments of an [`crate::Import`] reach them.
//!
//! In the program such an import takes numbers, one for each number that its arguments consist of, and
//! gives numbers back: what the function returns and then what it left in its [`Pass::Out`] and
//! [`Pass::InOut`] places. The code that a native target makes for the import puts them where C
//! expects them.

use crate::FuncId;

/// The name of an import that is no function: a program that is a library for C calls it in `main`, and its
/// [`Pass::Function`]s are the functions of the library.
pub const LIBRARY: &str = "vow.library";

/// The name of an import that is a function whose pointer the program got from C: the first of its parameters is
/// [`Pass::Target`].
pub const POINTER: &str = "vow.pointer";

/// A number as C has it. In the program it is an `F64` when `float`, a `Bool` when `truth`, and otherwise an `I64`
/// which holds the same number.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct CNumber {
    /// 1, 2, 4 or 8; of a float 4 or 8.
    pub bytes: u8,
    pub signed: bool,
    pub float: bool,
    /// A `bool` of C: one byte without a sign. Whatever C left in it, the program gets 0 or 1.
    pub truth: bool,
}

impl CNumber {
    pub const WORD: CNumber = CNumber { bytes: 8, signed: true, float: false, truth: false };
    pub const DOUBLE: CNumber = CNumber { bytes: 8, signed: true, float: true, truth: false };
    pub const FLOAT: CNumber = CNumber { bytes: 4, ..CNumber::DOUBLE };
    pub const TRUTH: CNumber = CNumber { bytes: 1, signed: false, float: false, truth: true };
}

/// A value of C: a number, or a struct of them.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct CValue {
    pub size: u32,
    pub align: u32,
    /// The numbers in it with their places, in ascending order.
    pub numbers: Vec<(u32, CNumber)>,
    /// Whether it is a struct, which C may pass in another way than its only number.
    pub structure: bool,
}

impl CValue {
    pub fn number(n: CNumber) -> CValue {
        CValue { size: n.bytes.into(), align: n.bytes.into(), numbers: vec![(0, n)], structure: false }
    }
}

/// One parameter of a function of C.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Pass {
    /// The next numbers.
    Value(CValue),
    /// The next number is an address in the program's memory; C gets the pointer.
    Address,
    /// Of an [`Entry`]: a pointer, which the function gets as an address of the program, from which loads and stores reach what is
    /// there. Null is 0. The memory of the program ends below or above it, unless the pointer is one into that.
    Memory,
    /// The next number is the pointer to the function that is called ([`POINTER`]). No parameter.
    Target,
    /// A pointer to a place with the next numbers.
    In(CValue),
    /// A pointer to a place that is all zeros, whose numbers afterwards are results.
    Out(CValue),
    /// Both.
    InOut(CValue),
    /// This number.
    Is(i64),
    /// A pointer to code that calls a function of the program.
    Function(Box<Entry>),
    /// No parameter: those after it are the `...` of the function.
    Rest,
}

/// How a function of the program is called from C.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Entry {
    /// It takes the numbers of `args`, in order.
    pub func: FuncId,
    /// [`Pass::Value`], [`Pass::Address`], [`Pass::In`] and [`Pass::Memory`] only. For an `Address` the function gets
    /// the pointer as the number that it is.
    pub args: Vec<Pass>,
    /// The function gives the numbers of it: one as it is, and several in a type with one constructor.
    pub ret: Option<CValue>,
}

/// A function of C, or a message of Objective-C.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Foreign {
    pub args: Vec<Pass>,
    pub ret: Option<CValue>,
}

impl Pass {
    /// The numbers that a call has for it.
    pub fn takes(&self) -> &[(u32, CNumber)] {
        match self {
            Pass::Value(v) | Pass::In(v) | Pass::InOut(v) => &v.numbers,
            Pass::Address | Pass::Memory | Pass::Target => &[(0, CNumber::WORD)],
            Pass::Out(_) | Pass::Is(_) | Pass::Function(_) | Pass::Rest => &[],
        }
    }

    /// The numbers that come back.
    pub fn gives(&self) -> &[(u32, CNumber)] {
        match self {
            Pass::Out(v) | Pass::InOut(v) => &v.numbers,
            _ => &[],
        }
    }
}

impl Foreign {
    /// Every number that a call takes.
    pub fn takes(&self) -> impl Iterator<Item = CNumber> + '_ {
        self.args.iter().flat_map(Pass::takes).map(|(_, n)| *n)
    }

    /// Every number that it gives.
    pub fn gives(&self) -> impl Iterator<Item = CNumber> + '_ {
        let ret = self.ret.iter().flat_map(|v| &v.numbers);
        ret.chain(self.args.iter().flat_map(Pass::gives)).map(|(_, n)| *n)
    }

    pub fn entries(&self) -> impl Iterator<Item = &Entry> {
        self.args.iter().filter_map(|a| if let Pass::Function(e) = a { Some(&**e) } else { None })
    }

    pub fn entries_mut(&mut self) -> impl Iterator<Item = &mut Entry> {
        self.args.iter_mut().filter_map(|a| if let Pass::Function(e) = a { Some(&mut **e) } else { None })
    }
}
