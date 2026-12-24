# ARM64: progress

Working file of the branch `feat/arm64`. It is deleted when the branch is done.

## Decisions

- One emitter (`a64opt.rs`) for macOS and Linux and for both modes. `--no-opt` is the same emitter
  without the optimising passes and without inlining, with every bounds check, and without a limit on
  frames, so it takes every program that `validate` accepts. The interpreter stays the reference.
- `par let` runs in order (`par::in_order`), `spawn` and channels are `E3050`, vector loops stay scalar.
- Registers: `x16`, `x17` and `v31` belong to the emitter, `x18` is never touched, `x28` is the address
  of the linear memory, `x29` is 0, `x30` is saved by functions that call.
- After `mopt::lower` the pass `a64low.rs` turns addresses into pointers (`x28 + a`), so that they fit
  the addressing modes of ARM64, and joins operations (`madd`, shifted operands, bit fields).
- Multiplication and addition of floats are never joined: the result would differ from x86-64.
- macOS: only functions of libSystem. Error numbers, flags, `struct stat`, socket addresses and
  directory entries are turned into those of x86-64 Linux, which the standard library knows.
- Everything with a limited range is relaxed in `a64.rs`: it starts short and grows.

## Done

- `ra.rs`, `mopt.rs`, `mir.rs` with the machine as a parameter; what x86-64 and WebAssembly get is byte for byte
  what `main` gives them (10,478 programs of the tests compared).
- `a64.rs` (encoder, labels, relaxation, compared with clang), `a64low.rs`, `a64opt.rs`, `a64rt.rs`,
  `a64mac.rs`, `macho.rs`, `elf.rs`; `Target::{Arm64Linux, Arm64Macos}` in the backend.
- The tests of the backend run on the native target of the host, and all pass on macOS ARM64.

## Next

1. The tests of the backend on Linux ARM64 in a container.
2. Targets in `crates/lower` and `crates/cli`; `vow run` and `vow test` on macOS.
3. The other tests on the host's own target, or skipped with a reason.
4. CI job; documents (`arm64.md`, LANGUAGE, README, ROADMAP, IO); measurements against clang.

## Ruled out

- A fixed address for the memory, as on x86-64: the position of everything is random on macOS, and
  there are registers enough for its address.
- `F_GETPATH` to see whether a directory is inside another one (`rename`): it needs the right to read it.
- `shutdown` to end listening on macOS: it fails with ENOTCONN; `disconnectx` does it.
