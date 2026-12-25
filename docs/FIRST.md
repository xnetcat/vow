# A first program

You need `vow` ([Install](INSTALL.md)) and a text editor. Put this into a file `hello.vow`:

```vow
proc main() {
  print_line("hello");
}
// prints: hello
```

```sh
vow run hello.vow
```

`vow run` checks the program, builds an executable and starts it. A program begins at `main`. `proc` declares a function that may do something, such as printing.

## A mistake that is found before the program runs

```vow
proc main() {
  // Three numbers, each of them 7. Their places are 0, 1 and 2.
  let a = Array.new(3, 7);
  print_line(a[2]);
  Array.drop(a);
}
// prints: 7
```

`a[2]` reads the last number. `Array.drop(a)` frees the memory; a program that forgets it is not accepted.

Now read a place that does not exist:

```vow-error
// expect: E2035
proc main() {
  let a = Array.new(3, 7);
  print_line(a[3]);
  Array.drop(a);
}
```

```text
hello.vow:3:16: error[E2035]: the arithmetic solver could not prove `hi`, argument 6 of `Array.get`
  |
3 |   print_line(a[3]);
  |                ^
  = this fact is false: `3 < 3` computes to `false`; change the values or the statement
```

- The first line has the place (line 3, column 16), a code, and what is wrong. `a[3]` is short for a call of `Array.get`, which needs two proofs: `lo`, that
  the index is not below zero, and `hi`, that it is less than the length.
- The lines that begin with `=` say why. Read them first.
- `vow guide E2035` explains the code and shows a repair.

No executable is made. The same holds for an index that is computed or read from a file: the program is accepted when the index is known to be in range, for
example inside of an `if` that tests it.

## A project

```sh
vow new greeter
cd greeter
vow run main.vow
vow test
```

`vow new` makes a directory with a program, a file of functions, a test for them, and notes for a coding agent. `vow new greeter --cli`, `--server` and `--page` begin with more ([Tools](TOOLS.md)).
The commands you need most:

| Command | |
|---|---|
| `vow check main.vow` | checks and builds nothing; takes a fraction of a second |
| `vow run main.vow` | checks, builds and starts |
| `vow build main.vow -o greeter` | makes an executable that you can copy to another computer |
| `vow test` | runs the tests ([Tests](TESTING.md)); with `--watch` again after each change |
| `vow fmt main.vow` | puts the file into the usual layout |

Next: [A tour in ten steps](TOUR.md), or the [cookbook](COOKBOOK.md).
