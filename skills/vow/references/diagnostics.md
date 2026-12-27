# Diagnostics and what to change

The first error counts; later ones often follow from it. When its message is not enough, `vow guide CODE` has a program with that error and its repair: for E0100, E0102, E1001, E1010,
E2001, E2002, E2011, E2012, E2014, E2035, E2037, E2050, E2070, E2501 to E2506, E2508 to E2510 and E2553. The others that come up:

| Code | What happened | Change |
|---|---|---|
| E1041 | `derive` lacks a function for a field | the same word in the `derive` of that field's type |
| E1050 | a service that nothing gives | `needs S` after the result type, or `provide S = ..` around the call |
| E2015 | a `proc` where a `fn` is wanted | `vec.drain` for `vec.free_all`, `vec.each` for `vec.fold`, or declare a `fn` |
| E2021 | the type of a `match` or `if` is not known | `let x: T = ..` |
| E2029 | `ref` on a type that is copied | leave the `ref` out |
| E2038, E2691 | a function too large to check | split it |
| E2061, E2062 | `?` without a place for the error, or before something that has no `free` | the `let .. else` of the message |
| E2081 | `_` stands for a constructor with an owned field | write those arms out, or `other => ..` and use `other` up |
| E3060 | a page's own thread would wait | `spawn`, and `work.receive` |
