# Third round (at acaa962b)

- `random_hidden.rs`: random programs with two and three unknown types. Copy it to `crates/recheck/tests/rev144.rs`.
  `VOW_CHAIN=1 VOW_HIDDEN=10000 VOW_SEED=3 cargo test --release -p vow-recheck --test rev144 random -- --nocapture`
  makes chains of declarations that hand on each other's bodies, over types that only the last call says. With the two `kept.rs` of 7cc82fa4 it finds the pair that depends on either of two types
  5 times in 590 programs (`FREED_ONLY=1`). Without `VOW_CHAIN` the declarations are made more freely, in groups too, and each group is checked in both orders.
- `random_kept.rs`: the same chains against the build. Copy it to `crates/lower/tests/rev144k.rs`.
- `hole.txt`: the smallest chain that 7cc82fa4 accepted. It uses the `later` and `Str` of the test.
- `types.txt`: twelve programs by hand for `../run.py`.
