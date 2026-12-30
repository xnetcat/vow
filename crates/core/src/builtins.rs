//! The builtin globals, shared by the parser (for name resolution and arity checks) and
//! the kernel (which gives them types and reduction rules). Types are in
//! `docs/LANGUAGE.md` section 5.2.

use crate::term::Arith;

/// What a global name refers to. The parser keeps one of these per known global.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GlobalKind {
    /// A data type with this many parameters.
    Data { params: u32 },
    /// A constructor taking the data type's `params` and then `fields` arguments.
    Ctor { params: u32, fields: u32 },
    /// A total function with this many parameters.
    Fn { params: u32 },
    /// A procedure with this many parameters.
    Proc { params: u32 },
    /// An axiom or a primitive type such as `i64`.
    Const,
    /// A `builtin type` with this many parameters.
    TypeConst { params: u32 },
}

pub const I64: &str = "i64";
pub const BOOL: &str = "Bool";
pub const BOOL_TRUE: &str = "Bool.true";
pub const BOOL_FALSE: &str = "Bool.false";
pub const UNIT: &str = "Unit";
pub const UNIT_UNIT: &str = "Unit.unit";

pub const I64_ADD: &str = "i64.add";
pub const I64_SUB: &str = "i64.sub";
pub const I64_MUL: &str = "i64.mul";
pub const I64_DIV: &str = "i64.div";
pub const I64_REM: &str = "i64.rem";
/// The bit operations. The count of a shift, the second argument, is taken modulo 64.
pub const I64_AND: &str = "i64.and";
pub const I64_OR: &str = "i64.or";
pub const I64_XOR: &str = "i64.xor";
pub const I64_SHL: &str = "i64.shl";
pub const I64_SHR_U: &str = "i64.shr_u";
pub const I64_SHR_S: &str = "i64.shr_s";
pub const I64_EQ: &str = "i64.eq";
pub const I64_LT: &str = "i64.lt";
pub const I64_LE: &str = "i64.le";
/// How many zeros are below the lowest bit that is set; 64 for 0.
pub const I64_CTZ: &str = "i64.ctz";

/// Whether the exact result of `+`, `-` or `*` is an `i64`.
pub const I64_ADD_FITS: &str = "i64.add_fits";
pub const I64_SUB_FITS: &str = "i64.sub_fits";
pub const I64_MUL_FITS: &str = "i64.mul_fits";
/// `i64.add` and its like with a proof, the third argument, that the exact result fits.
pub const I64_ADD_EXACT: &str = "i64.add_exact";
pub const I64_SUB_EXACT: &str = "i64.sub_exact";
pub const I64_MUL_EXACT: &str = "i64.mul_exact";
/// The same without one: a program that computes a result that does not fit stops there. For the
/// logic the value is that of `i64.add`, since nothing after the stop runs.
pub const I64_ADD_OR_STOP: &str = "i64.add_or_stop";
pub const I64_SUB_OR_STOP: &str = "i64.sub_or_stop";
pub const I64_MUL_OR_STOP: &str = "i64.mul_or_stop";

/// What the elaborator writes in a proc in front of `i64.add_exact`, where the sum would else be an `i64.add_or_stop`: a proc, so
/// what it returns, the proof that the sum fits, is there only behind a call that has come back. `std/builtins.vow` declares it.
pub const I64_ADD_MUST_FIT: &str = "i64.add_must_fit";
pub const I64_SUB_MUST_FIT: &str = "i64.sub_must_fit";
pub const I64_MUL_MUST_FIT: &str = "i64.mul_must_fit";

/// The functions of each operator on `i64`.
pub struct Overflowing {
    pub op: Arith,
    pub wraps: &'static str,
    pub fits: &'static str,
    pub exact: &'static str,
    pub or_stop: &'static str,
    pub must_fit: &'static str,
}

pub const OVERFLOWING: [Overflowing; 3] = [
    Overflowing {
        op: Arith::Add,
        wraps: I64_ADD,
        fits: I64_ADD_FITS,
        exact: I64_ADD_EXACT,
        or_stop: I64_ADD_OR_STOP,
        must_fit: I64_ADD_MUST_FIT,
    },
    Overflowing {
        op: Arith::Sub,
        wraps: I64_SUB,
        fits: I64_SUB_FITS,
        exact: I64_SUB_EXACT,
        or_stop: I64_SUB_OR_STOP,
        must_fit: I64_SUB_MUST_FIT,
    },
    Overflowing {
        op: Arith::Mul,
        wraps: I64_MUL,
        fits: I64_MUL_FITS,
        exact: I64_MUL_EXACT,
        or_stop: I64_MUL_OR_STOP,
        must_fit: I64_MUL_MUST_FIT,
    },
];

pub const IO_PRINT_I64: &str = "io.print_i64";

/// The constant of proc types: `proc(x: A) -> B` is `(x: A) -> proc(B)`. A keyword, so no
/// program can declare it or write it by itself.
pub const PROC: &str = "proc";

/// The builtin type of string literals, declared by the standard library.
pub const STR: &str = "Str";
/// The builtin array type, declared by the standard library.
pub const ARRAY: &str = "Array";
/// The builtin type of byte buffers, declared by the standard library.
pub const BYTES: &str = "Bytes";

/// The functions that `std/builtins.vow` declares with `builtin` and that lowering
/// implements (LANGUAGE.md 9.3).
pub const ARRAY_NEW: &str = "Array.new";
pub const ARRAY_GET: &str = "Array.get";
pub const ARRAY_SET: &str = "Array.set";
pub const ARRAY_LEN: &str = "Array.len";
pub const ARRAY_DROP: &str = "Array.drop";
pub const BYTES_NEW: &str = "Bytes.new";
pub const BYTES_GET: &str = "Bytes.get";
pub const BYTES_SET: &str = "Bytes.set";
pub const BYTES_LEN: &str = "Bytes.len";
pub const BYTES_DROP: &str = "Bytes.drop";
pub const BYTES_TO_STR: &str = "Bytes.to_str";
pub const STR_LEN: &str = "Str.len";
pub const STR_BYTE: &str = "Str.byte";
pub const STR_PUSH: &str = "Str.push";
pub const STR_CONCAT: &str = "Str.concat";
pub const STR_EQ: &str = "Str.eq";
pub const STR_CLONE: &str = "Str.clone";
pub const STR_TO_BYTES: &str = "Str.to_bytes";
pub const STR_FROM_I64: &str = "Str.from_i64";
pub const STR_DROP: &str = "Str.drop";
pub const IO_PRINT_STR: &str = "io.print_str";
/// The builtin type of open files and connections, declared by `std/io.vow`, and the
/// builtin that ends one.
pub const IO_HANDLE: &str = "io.Handle";
pub const IO_CLOSE: &str = "io.close";

/// The builtin type of floating point numbers (IEEE 754 binary64), declared by the
/// standard library, and its operations. The kernel never computes them.
pub const F64: &str = "f64";
pub const F64_ADD: &str = "f64.add";
pub const F64_SUB: &str = "f64.sub";
pub const F64_MUL: &str = "f64.mul";
pub const F64_DIV: &str = "f64.div";
pub const F64_EQ: &str = "f64.eq";
pub const F64_LT: &str = "f64.lt";
pub const F64_LE: &str = "f64.le";
pub const F64_MIN: &str = "f64.min";
pub const F64_MAX: &str = "f64.max";
pub const F64_NEG: &str = "f64.neg";
pub const F64_ABS: &str = "f64.abs";
pub const F64_SQRT: &str = "f64.sqrt";
pub const F64_FLOOR: &str = "f64.floor";
pub const F64_CEIL: &str = "f64.ceil";
pub const F64_TRUNC: &str = "f64.trunc";
pub const F64_ROUND: &str = "f64.round";
pub const F64_FROM_I64: &str = "f64.from_i64";
pub const F64_TO_I64: &str = "f64.to_i64";
pub const F64_FROM_BITS: &str = "f64.from_bits";
pub const F64_TO_BITS: &str = "f64.to_bits";

/// The builtin type of growable arrays, and the functions that `std/vec.vow` declares with
/// `builtin` and that lowering implements. A program that does not import that file may
/// declare these names itself, so a name alone never says that it is the builtin.
pub const VEC: &str = "vec.Vec";
pub const VEC_NEW: &str = "vec.new";
pub const VEC_WITH_CAPACITY: &str = "vec.with_capacity";
pub const VEC_LEN: &str = "vec.len";
pub const VEC_AT: &str = "vec.at";
pub const VEC_PUSH: &str = "vec.push";
pub const VEC_POP: &str = "vec.pop";
pub const VEC_SWAP: &str = "vec.swap";
pub const VEC_EXCHANGE: &str = "vec.exchange";
pub const VEC_SET: &str = "vec.set";
pub const VEC_FREE: &str = "vec.free";
pub const VEC_DROP: &str = "vec.drop";
/// The views that `std/vec.vow` and `std/text.vow` declare.
pub const VEC_PART: &str = "vec.Part";
pub const TEXT_PART: &str = "text.Part";

/// The builtin functions that are projections: applied to a place, such a call is itself a
/// place, a part of the value that its one `ref` parameter borrows.
pub const PROJECTIONS: &[&str] = &[VEC_AT];

/// The types with elements by number, each with the function that `a[i]` is for a value
/// of the type. All are builtin but the parts, which `std/` declares. The parameters of the function are those of the type, the value, the number and
/// the proofs that it is in bounds.
pub const INDEXED: &[(&str, &str)] = &[
    (ARRAY, ARRAY_GET),
    (VEC, VEC_AT),
    (STR, STR_BYTE),
    (BYTES, BYTES_GET),
    (I32S, "I32s.get"),
    (I16S, "I16s.get"),
    (F32S, "F32s.get"),
    (VEC_PART, "vec.part_at"),
    (TEXT_PART, "text.part_at"),
];

/// The function that counts the elements of each of [`INDEXED`].
pub const COUNTED: &[(&str, &str)] = &[
    (ARRAY, ARRAY_LEN),
    (VEC, VEC_LEN),
    (STR, STR_LEN),
    (BYTES, BYTES_LEN),
    (I32S, "I32s.len"),
    (I16S, "I16s.len"),
    (F32S, "F32s.len"),
    (VEC_PART, "vec.part_len"),
    (TEXT_PART, "text.part_len"),
];

/// The functions of the standard library that the parts of `$"..{x}.."` are, together with
/// `Str.concat`: each adds something to a text, and `std.append` frees what it added.
pub const STD_PUSH_I64: &str = "std.push_i64";
pub const STD_APPEND: &str = "std.append";
pub const STD_SHOW_BOOL: &str = "std.show_bool";
/// What `a == b` is for two `Bool`s.
pub const STD_EQ_BOOL: &str = "std.eq_bool";
/// `a <= b` for strings and for `Bool`, which is also what their instances of `std.Ord` have.
pub const STD_LE_STR: &str = "std.le_str";
pub const STD_LE_BOOL: &str = "std.le_bool";
/// Declared by `std/float.vow`, which a program imports.
pub const FLOAT_PUSH: &str = "float.push";
/// What `print(x)` calls: it prints a text and frees it.
pub const STD_PRINT: &str = "std.print";

/// The builtin types whose values stand for something outside the program's values: an end of
/// a channel (`std/chan.vow`), a stored function (`std/fun.vow`). Their only operations are
/// procs, and no law speaks of them, so for the logic each is one fixed set, whatever its
/// arguments are. That is why a data type may mention itself in these arguments
/// (docs/LANGUAGE.md 5.3). Nothing may be added here that a `builtin fn`, an axiom or a rule of
/// the kernel says something about: `crates/syntax/tests/laws.rs` checks the library for it.
pub const HANDLES: &[&str] = &[CHAN_SENDER, CHAN_RECEIVER, FUN_PROC, FUN_ONCE];
pub const CHAN_SENDER: &str = "chan.Sender";
pub const CHAN_RECEIVER: &str = "chan.Receiver";
/// The builtin types of stored functions, declared by `std/fun.vow`, and their operations.
pub const FUN_PROC: &str = "fun.Proc";
pub const FUN_ONCE: &str = "fun.Once";
pub const FUN_NEW: &str = "fun.new";
pub const FUN_CALL: &str = "fun.call";
pub const FUN_DROP: &str = "fun.drop";
pub const FUN_ONCE_NEW: &str = "fun.once";
pub const FUN_RUN: &str = "fun.run";
pub const FUN_DROP_ONCE: &str = "fun.drop_once";

/// The builtin types of arrays of narrow numbers, declared by the standard library, with the
/// functions `new`, `len`, `get`, `set` and `drop` of each.
pub const I32S: &str = "I32s";
pub const I16S: &str = "I16s";
pub const F32S: &str = "F32s";
/// The builtin type of counted handles to one value, declared by `std/arc.vow`, and its operations.
pub const ARC: &str = "arc.Arc";
pub const ARC_NEW: &str = "arc.new";
pub const ARC_CLONE: &str = "arc.clone";
pub const ARC_AT: &str = "arc.at";
pub const ARC_RELEASE: &str = "arc.release";
/// The builtin types with one parameter `T` whose values are finitely many values of `T` behind a pointer: for the logic a finite
/// sequence, and one of exactly one. So a data type may contain itself there (docs/LANGUAGE.md 5.3).
pub const SEQUENCES: &[&str] = &[VEC, ARC];
/// To the nearest number that an `F32s` holds.
pub const F32S_ROUND: &str = "F32s.round";
/// The high half of the product of two numbers without sign. The kernel never computes it.
pub const I64_MUL_HIGH: &str = "i64.mul_high";

/// `x with { a = e }` between the parser and the kernel: a match on `x` with the arm `%with`, which
/// binds `%with_N_a` for the field `a`, where `N` is a number of this form, and a call of `%with` with the new values in it.
pub const WITH: &str = "%with";
/// Before the number and the name of a field in such an arm.
pub const WITH_FIELD: &str = "%with_";
/// The number of elements of a value that `a[i]` reads, between the parser and the kernel, and the arm
/// that gives an element a name.
pub const LENGTH: &str = "%length";
pub const EACH: &str = "%each";
/// The name of the proof that a branch of `a && b` and `a || b` has of `a`, between the parser and the kernel. In
/// an `if` that a program writes it is `_`: there only the side that is taken is computed.
pub const OPERAND: &str = "%operand";
/// The names of forms that a declaration mentions like a global before the kernel has seen it, although nothing
/// declares them. What each stands for is in the elaborated declaration.
pub const FORMS: &[&str] = &[WITH, LENGTH, USE, WITHOUT];
/// `auto(f, !g)` between the parser and the kernel is `%use(f, %without(g, auto))`: the lemmas that `auto` is told to use, and to leave
/// out.
pub const USE: &str = "%use";
pub const WITHOUT: &str = "%without";
/// The constructor of a refinement type, and its field for the value.
pub const REFINED: &str = "of";
pub const REFINED_VALUE: &str = "self";

/// The lemma the kernel derives for a `decreases` function `f` is named `f` followed by
/// this suffix (LANGUAGE.md 8.1).
pub const UNFOLD_SUFFIX: &str = ".unfold";

/// The field of a term that stands for an argument which a call leaves to the instance for a type (LANGUAGE.md 5.14): the
/// kernel checks the term itself, once the type of the parameter is known.
pub const LEFT_BY: &str = "%by";
/// The same for one among the first arguments of a call that leaves these out, so that others can show it.
pub const LEFT_BY_FIRST: &str = "%by.first";

/// Names that the parser turns into dedicated term nodes, never into `Global`.
pub const SPECIAL_EQ: &str = "Eq";
pub const SPECIAL_REFL: &str = "refl";
pub const SPECIAL_EQ_ELIM: &str = "Eq.elim";

/// Every builtin global with its kind.
pub const BUILTINS: &[(&str, GlobalKind)] = &[
    (I64, GlobalKind::Const),
    (BOOL, GlobalKind::Data { params: 0 }),
    (BOOL_TRUE, GlobalKind::Ctor { params: 0, fields: 0 }),
    (BOOL_FALSE, GlobalKind::Ctor { params: 0, fields: 0 }),
    (UNIT, GlobalKind::Data { params: 0 }),
    (UNIT_UNIT, GlobalKind::Ctor { params: 0, fields: 0 }),
    (I64_ADD, GlobalKind::Fn { params: 2 }),
    (I64_SUB, GlobalKind::Fn { params: 2 }),
    (I64_MUL, GlobalKind::Fn { params: 2 }),
    (I64_DIV, GlobalKind::Fn { params: 3 }),
    (I64_REM, GlobalKind::Fn { params: 3 }),
    (I64_AND, GlobalKind::Fn { params: 2 }),
    (I64_OR, GlobalKind::Fn { params: 2 }),
    (I64_XOR, GlobalKind::Fn { params: 2 }),
    (I64_SHL, GlobalKind::Fn { params: 2 }),
    (I64_SHR_U, GlobalKind::Fn { params: 2 }),
    (I64_SHR_S, GlobalKind::Fn { params: 2 }),
    (I64_EQ, GlobalKind::Fn { params: 2 }),
    (I64_LT, GlobalKind::Fn { params: 2 }),
    (I64_LE, GlobalKind::Fn { params: 2 }),
    (I64_CTZ, GlobalKind::Fn { params: 1 }),
    (I64_ADD_FITS, GlobalKind::Fn { params: 2 }),
    (I64_SUB_FITS, GlobalKind::Fn { params: 2 }),
    (I64_MUL_FITS, GlobalKind::Fn { params: 2 }),
    (I64_ADD_EXACT, GlobalKind::Fn { params: 3 }),
    (I64_SUB_EXACT, GlobalKind::Fn { params: 3 }),
    (I64_MUL_EXACT, GlobalKind::Fn { params: 3 }),
    (I64_ADD_OR_STOP, GlobalKind::Fn { params: 2 }),
    (I64_SUB_OR_STOP, GlobalKind::Fn { params: 2 }),
    (I64_MUL_OR_STOP, GlobalKind::Fn { params: 2 }),
    (IO_PRINT_I64, GlobalKind::Proc { params: 1 }),
    (PROC, GlobalKind::TypeConst { params: 1 }),
];
