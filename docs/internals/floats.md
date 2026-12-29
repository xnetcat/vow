# Floating point inside of the compiler

[`../FLOATS.md`](../FLOATS.md) is about using it.

- **IR.** A float has the type `Ty::F64`, a constant is `Expr::F64(bits)`, and the operations are the primitives whose names begin with `F`. The
  optimiser folds them with the rounding of the target, and uses only rules that hold for every value: `x *. 1.0` is `x`, but `x +. 0.0` is
  not `x` (for `-0.0`), and `x -. x` is not zero (for infinity).
- **`f32`.** A value is an `f64` that rounding does not change. `crates/lower/src/small.rs` finds the proof of it in the declaration and stores the field with the instruction
  for 32 bits, which loses nothing then. `F32s.round` is `FRound32` in the IR, and the optimiser leaves it out where the number is rounded already. `constant.rs` computes it in tables.
- **MIR.** Floats are values of a class of their own.
- **x86-64.** That class has `xmm0` to `xmm15`, with SSE2, which every x86-64 has. Rounding to an integral value takes a few instructions, since
  SSE4.1 is not assumed. Code for processors with AVX2 (the second copy of a function with vectors, and all code with `--cpu avx2`) uses the
  forms with three operands and rounds with one instruction, `vroundsd`. The results are the same. A float that is needed after a call to a function that is not inlined is kept in the frame.
- **ARM64.** The class has `d0` to `d30`, of which a call keeps eight. There is one instruction for each rounding.
- **WebAssembly, and the plain emitters.** A float is an `f64` local or a stack slot.

A NaN may have any bits in a register. They become the canonical ones where they can be seen: by `f64.to_bits`, and when a NaN is passed to
the host.
