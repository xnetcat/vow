### What has to be changed in a program from 0.3

- `vow check` refuses more generic calls that are given a type with a function in it (`E2509`): where the generic code has a function that is given a function and returns its `T`, as `k: (f: (n: i64) -> i64) -> T`,
  where an equation such as `Eq(Type, T, i64)` or a type `P(T)` with an unknown `P` tells it which type `T` is, and where the type comes out of a field. Such code could keep a function that borrows a text, and call it
  after the text was freed. Let the call give a value that is no function, or write the code for the function type itself.
  Only proofs can meet this: code that runs with such types could not be built before either. Nothing in the library, the examples and the apps had to change.

### The language and its checkers

- The rule that a function does not outlive what it borrows holds also where generic code cannot see that its type is that of a function. Both checkers ask for it where the type is given. The message names the
  type, what it is given for, and what to write instead. What may still be kept until the program is built is named in `docs/LANGUAGE.md` 7.2: in a `fun.Proc`, by a thread and in a channel.
