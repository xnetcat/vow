# A first program

You need the command `vow` ([Install](install.md)) and an editor. Put this into a file `hello.vow`:

[hello.vow](first/hello.vow)

```sh
vow run hello.vow
```

`vow run` checks the program, translates it to machine code, and starts it. `main` is where a program begins, and the number at its
end is the exit status: 0 says that all went well. A `proc` is a function that does things, such as printing.

## A mistake that is found before the program runs

Now three numbers in a row:

[numbers.vow](first/numbers.vow)

`Array.new(i64, 3, 7)` makes them: whole numbers (`i64`), three of them, each 7. `Array.get` reads one. `Array.drop` gives the memory
back. That is written out in Vow, and forgetting it is an error; there is no garbage collector that would do it later.

Change the 2 to a 3. There is no such place:

[numbers-wrong.vow](first/numbers-wrong.vow)

In other languages this stops the program while it runs, or reads something that is not yours. Here there is no program: `vow` says
that `3 < 3` is false, and shows where. Because this is settled now, nothing is tested when the program runs.

## A package

```sh
vow new greeter
cd greeter
vow run main.vow
vow test
```

`vow new` makes a directory with a library, a program that uses it, tests, and an `AGENTS.md` for a coding agent, if you work with
one. `vow check main.vow` only checks, which is what you do most of the time. `vow fmt main.vow` puts a file into the usual layout.

Next: [A tour in ten steps](tour.md).
