# Threads

Reference and guide text for part F of version 2, in the style of `LANGUAGE.md` sections 5
and 9. Each section gives the rule, why it is sound, and what checks it.

A program of this language cannot have a data race. That is not a new check: a value that can
change or be freed has one owner, a borrowed one is only read, and the two forms below keep it
so when more than one thread runs.

## 1. `par let`

**Rule.** `par let` runs calls at the same time and waits for all of them:

```text
stmt   ::= ... | "par" "let" branch ("," branch)+ ";"
branch ::= IDENT (":" expr)? "=" expr
```

Every *branch* is a call. `par` is not a reserved word: it has this meaning only in front of `let`.

```vow
proc sum(lo: i64, hi: i64) -> i64 {
  if hi - lo <= 1000 {
    loop (i: i64 = lo, s: i64 = 0) -> i64 {
      if i < hi { continue(i + 1, s + i) } else { break(s) }
    }
  } else {
    let mid = lo + i64.div(hi - lo, 2, auto);
    par let a = sum(lo, mid), b = sum(mid, hi);
    a + b
  }
}

// prints: 499999500000
proc main() -> i64 {
  io.print_i64(sum(0, 1000000));
  0
}
```

1. **Meaning.** `par let x = f(a), y = g(b); e` means what `let x = f(a); let y = g(b); e` means.
   A compiler may produce the code of the second for the first, and for WebAssembly this one
   does.
2. **A branch is a call that can run on its own** (`E2530`): of a `fn` or `proc` declared with a body, or
   of a variable of function type, with all arguments. It is not a constructor, a `builtin` or an
   `extern proc`: write a `fn` that calls it.
3. **All arguments of all branches are evaluated first**, from left to right, before any
   branch starts. A proc call in an argument is hoisted to before the whole statement (5.7).
4. **A branch does not mention the result of an earlier branch**, neither in its call nor in its
   type (`E2531`).
5. **What one branch borrows no other branch consumes** (`E2532`). A branch borrows the roots
   (types.md, section 4) of what is passed for the `ref` parameters of its call, from the start
   of the statement to its end. A place inside another argument is only read while the arguments
   are evaluated: after `par let a = f(Array.get(i64, n, v, 0, auto, auto)), b = g(v);` nothing is wrong. Two
   branches may borrow the same variable, and a variable that two branches consume is `E2502`, as it
   is for the `let`s.
6. A `par let` may stand wherever a `let` that exists at run time may, in a `proc` and in a `fn`; the
   branches in a `fn` are calls of `fn`s (`E1010`). In ghost code it is a way to write the `let`s.

```vow-error
// expect: E2531
proc one() -> i64 { 1 }
proc twice(n: i64) -> i64 { n + n }
proc main() -> i64 {
  par let a = one(), b = twice(a);
  b - 2
}
```

```vow-error
// expect: E2532
proc count(ref s: Str) -> i64 { Str.len(s) }
proc done(s: Str) -> Unit { Str.drop(s) }
proc main() -> i64 {
  let s = "text";
  par let n = count(s), u = done(s);
  n - 4
}
```

**What is not specified** is one thing: the order of the *effects* of different branches. Two
branches that print may print in any order, with their lines mixed; what one print writes stays in one piece.
The effects of one branch keep their order, all of them come after what was before the
statement and before what follows it. A branch that ends the program (memory runs out) or that
never ends may do so before, during or after the effects of another.

**Results are determined.** The value of a call of a `fn` is given by its arguments: what other
threads do cannot change it, because there is nothing in it that they can reach. The same holds for a
`proc` as far as it does not ask the outside world (a file, the clock, a channel). So a program
whose branches have no effect prints the same in every run, with any number of processors, and
the same as when its branches run one after the other.

**In core terms** the statement is the nested `let`s, each but the last marked `with next`. The
mark has no meaning for typing, reduction or equality: two terms that differ in marks are
equal, and nothing the kernel or the second checker knows about a term depends on one. No axiom and no
rule about parallel evaluation is added to the logic.

**Why it is sound.** That the meaning is the same has to be shown for the compiled program. Take two
branches `f(a)` and `g(b)` whose arguments are values.

- *Memory a branch can change or free* is reached from a linear value it owns: every block has one
  owner, and in place updates and `free` consume it (9.6). The linear values that `f(a)` owns are
  those among `a`, what it makes, and what those contain. Each was consumed when the arguments were
  evaluated, so by the rules of 9.5 the same value is not an argument of `g(b)`, and rule 5 says
  that `g(b)` does not borrow it or a part of it. Results of earlier branches could only be reached through
  their names, and rule 4 excludes that.
- *Memory both can reach* is reached through borrowed values. A borrowed value is only read:
  no builtin changes a value it borrows, except the counters inside a channel, which are read and
  written under a lock (section 3). The variable that owns it lives in the frame of the caller, or
  of a caller of that, and it is not consumed before the statement ends: not by a branch, by
  rule 5, and not by the caller, which waits.
- *The runtime library* has state of its own: the free lists of the allocator, the counters and
  the output that is held back. Section 5 says how threads share it.

So no memory is written by one branch and read or written by the other, their steps commute, and
the effect on memory of any interleaving is that of one after the other. The waiting at the end
makes everything a branch wrote visible to the caller.

**What checks it.** Rules 2, 4 and 5 are checked by the ownership checker (`crates/linear`), which sees
the elaborated term. The second checker (`crates/recheck`) checks rules 2 and 4 again, on its own
(`E2538`). It does not check rule 5, as it does not check the other rules of ownership (9.5): that `E2532` is
right rests on the ownership checker alone, and `crates/linear/tests/random.rs` compares it with a
reference that enumerates paths. The parser gives `par let` its meaning, so rule 3 is a
matter of lowering: it binds every argument to a variable before the branches.

## 2. `spawn`

**Rule.** `spawn f(a, b);` evaluates the arguments, starts a thread that calls `f` with them, and goes
on without waiting. `spawn` has this meaning only in front of a name at the start of a statement.

1. `f` is a `proc` declared with a body, or a variable of a proc type (`E2530`); its result is `Unit`.
2. It owns its arguments: a parameter that is `ref` is an error (`E2533`), because
   nothing says how long the thread will need what it borrows.
3. The thread runs until its call returns or until the program ends, whichever comes first. The program
   ends when `main` returns, whatever its threads are doing; nothing waits for them. There is no
   handle for a thread and no way to stop one: use a channel to wait for it or to tell it something.
4. `vow build --target wasm` rejects a program that can reach a `spawn` (`E3050`): a WebAssembly module
   has one thread, and running the call to its end first would be another program.

```vow-error
// expect: E2533
proc show(ref s: Str) -> Unit { io.print_str(s) }
proc main() -> i64 {
  let s = "text";
  spawn show(s);
  Str.drop(s);
  0
}
```

**Why it is sound.** The statement is `let _: Unit = f(a, b);` with a mark, so the kernel and the
ownership checker treat the arguments as consumed by a call. No name for any part of them is left with the
caller, and none is borrowed, so from here on the thread and the rest of the program can reach the
same block only through a channel. The call is a proc call: what it does is not visible to the
logic.

**A thread is a thread of the operating system.** It may wait (for a connection, a file, a
channel) without holding up others. It costs some tens of microseconds to start and at least 8 KiB of memory; for
pieces of a computation use `par let`, which starts no thread for them. When the system refuses
to start one, the program ends like one that runs out of memory (status 134), with a message.
