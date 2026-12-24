//! Vectors (`Ty::V128`, `Ty::V256`, `PrimOp::Simd`): what the operations mean (`meaning.rs`), and a program that does
//! the same without any (`scalar.rs`).

pub(crate) mod meaning;
pub(crate) mod scalar;
