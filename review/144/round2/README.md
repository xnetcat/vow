# Second round (at 7cc82fa4)

- `disagree.vow`: a right program on which the two checkers disagree (`E4107`).
- `wrapper.vow`: a right program that `main` builds and the branch refuses.
- `attacks/h1.txt` to `h6.txt`: programs by hand for `../run.py`: bodies that bring two together indirectly, results, partial applications, loops, groups, services, interfaces, `compile fn`.
- `random_hidden.rs`: random programs with things like `with_tx`, and lists that are damaged in 13 ways. Copy it to `crates/recheck/tests/rev144.rs`.
  `VOW_HIDDEN=10000 VOW_SEED=7919 cargo test --release -p vow-recheck --test rev144 random -- --nocapture` finds the disagreement.
  The test `compiled` sets `compile` on a lemma that the kernel took without it, and compares the two checkers.
- `random_kept.rs`: the same against the build. Copy it to `crates/lower/tests/rev144k.rs`.
- `cache.sh`: a module behind another one changes only what it brings together, with a cache. It expects the compiler as `../vow-new2`.
- `cost2.py`, `cost3.py`: time and memory for wide declarations, beside `vow-new2` and `vow-main`.

Some programs in `h1.txt` are not well typed (`E1001`, `E1008`, `E1016`); they come again in `h2.txt` and `h3.txt`.
