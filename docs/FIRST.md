# A first program

You need `vow` ([Install](INSTALL.md)) and any text editor. On the site you can also change and run the programs right where they stand.

Put this into a file with the name `hello.vow`:

```vow
proc main() {
  print_line("hello");
}
// prints: hello
```

```sh
vow run hello.vow
```

`vow run` checks the program, makes a real executable out of it, and starts that. A program begins at `main`. The word `proc` declares a
function that does something, such as printing.

## A mistake that is found before the program runs

Here are three numbers in a row:

```vow
proc main() {
  // Three numbers, each of them 7. Their places are 0, 1 and 2.
  let a = Array.new(3, 7);
  print_line(a[2]);
  Array.drop(a);
}
// prints: 7
```

`Array.new(3, 7)` makes an array of three numbers, each of them 7. `a[2]` reads the last one. `Array.drop(a)` gives the memory back. In
JavaScript or Python that happens by itself, some time later. In Vow you write it, and if you forget it, the program is not accepted.

Now read a place that does not exist:

```vow-error
// expect: E2035
proc main() {
  let a = Array.new(3, 7);
  print_line(a[3]);
  Array.drop(a);
}
```

JavaScript would print `undefined`, Python would stop with an `IndexError`, C would print whatever happens to be in memory there, all
of them when somebody runs the program. Vow does not make a program at all. To read `a[3]`, it has to be certain that 3 is less than 3, and that
is false.

That is the idea of the whole language: **a program that can read outside of an array is not accepted.** Not only for a number like 3, which
is easy to see, but also for an index that is calculated or typed in by somebody. How this can work is what the next pages are about.

## Reading a message

```text
hello.vow:3:16: error[E2035]: the arithmetic solver could not prove `hi`, argument 6 of `Array.get`
  |
3 |   print_line(a[3]);
  |                ^
  = this fact is false: `3 < 3` computes to `false`; change the values or the statement
```

- The first line has the place, here line 3 and column 16, a code, and what is wrong. `a[3]` is a short way to write a call of `Array.get`. Two
  of the things it asks for are proofs: `lo`, that the place is not below zero, and `hi`, that it is not too high.
- The lines that begin with `=` say why. Read them first.
- `vow guide E2035` explains a code, with an example and its repair.

## A project

```sh
vow new greeter
cd greeter
vow run main.vow
vow test
```

`vow new` makes a directory with a program, a file of functions that it uses, tests for these, and notes for a coding agent, in case you
work with one. The commands that you will need most:

| Command | |
|---|---|
| `vow check main.vow` | only checks, which takes a fraction of a second. Do it after every small change |
| `vow run main.vow` | checks, builds and starts |
| `vow build main.vow -o greeter` | makes an executable, which you can copy to another computer |
| `vow test` | runs the tests ([Tests](TESTING.md)) |
| `vow fmt main.vow` | puts the file into the usual layout |

Next: [A tour in ten steps](TOUR.md).
