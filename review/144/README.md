# Files of the review of PR 144 (at 370b0e46)

- `cost.py`: a right program of 30 KB for which both checkers need 17 s and 4.2 GB. `main` needs 0.12 s and 25 MB.
- `third-form.vow`, `transaction.vow`, `unreached.vow`: right programs that `main` builds and the branch refuses. `transaction-service.vow` is one that both take.
- `attacks/*.txt`, `run.py`: programs by hand. `VOW=path/to/vow python3 run.py attacks/1.txt` says for each what `check`, `build` and the program say. `run.py` writes into `a/` beside it.
- `e2549.py N SEED`: right programs with functions behind types, by a path `vow-new` beside it, or the name in `V`.
- `random_hidden.rs`: the random programs of `crates/recheck/tests/hidden.rs` with functions of a higher order, `if` between functions, types that are computed, and lists that are damaged in six ways
  for the second checker. Copy it to `crates/recheck/tests/`. `VOW_EXTRA=2 VOW_HIDDEN=8000 VOW_SEED=7 cargo test --release -p vow-recheck --test random_hidden random -- --nocapture`.
  `FILE=x.vow TIMES=1 .. dump` prints the lists of a file and the time of each checker.
- `random_kept.rs`: the same for `crates/lower/tests/kept.rs`, one order deeper. `SHORT=750 VOW_KEPT=2500 VOW_SEED=4` prints short programs that only the checker refuses.
