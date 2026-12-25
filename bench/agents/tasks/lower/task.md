`main.vow` uses `lower_bound` from a file `lower.vow`, which is missing. Write it: `proc lower_bound(n: i64, ref a: Array(i64, n), x: i64) -> Place(n)`
searches the sorted array `a` by halving and finds the first place whose number is not less than `x`, or `n` when all are less. The type `Place` is yours
to declare in `lower.vow`. `main.vow` must check without any change to it: it reads `a[p.at]` after testing only `p.at < 6`, and it uses `p.at` as the length of
a loop. So what is known about `at` has to be in the type.
