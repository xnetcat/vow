# ARM64, phase 4: progress (deleted at the end)

Branch `feat/arm64-3`, from main at 165f7ab.

## Done
- Release build; `target/tmp/work/vow-merge` is the compiler as merged, to compare speed with.
- A on macOS: 153 targets, 1485 tests, none failed; `ci/examples.py` (44 programs) and `ci/arm_orders.py` (15) as well. The conflicts
  that were resolved read right, and `Elem::Shared` fits the table: each `LoadWord` and `StoreWord` has a row.
- B and C: emitter, allocator (`Machine::halves`), tests. Costs are still those of x86-64.

## Next
- A: the suite on Linux in OrbStack.
- Costs of pairs on ARM64 by measurement, sieve and wordcount. Planted errors, numbers, documents.

## Ruled out
