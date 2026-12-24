# Tests

A proof covers all cases, but it only says what you stated, and some things are hard to state or to prove. For these there are tests.

## A test

A test is a `proc` whose name begins with `test.` and which says `true` when all is well. Tests stand in a file of their own or beside what
they test:

```vow
fn double(x: i64) -> i64 { x + x }

proc test.double_of_two() -> Bool { double(2) == 4 }
```

```sh
vow test                # all tests of the package
vow test numbers.vow    # those of one file
```

Each test is a program of its own, so one that hangs or runs out of memory does not take the others with it. A test that passed is not run again
until something that it uses has changed.

## Let it look for the mistake

Here is a function with a mistake, and a test that does not find it:

```vow
// fails: test.largest_is_in_the_list
import "std/gen.vow";
import "std/vec.vow";

// The largest number of a list.
fn largest(ref v: vec.Vec(i64)) -> i64 {
  vec.fold(v, 0, fn(best, ref x) => if best < x { x } else { best })
}

// How often `x` is in the list.
fn times(ref v: vec.Vec(i64), x: i64) -> i64 {
  vec.fold(v, 0, fn(n, ref y) => if x == y { n + 1 } else { n })
}

proc test.largest_of_three() -> Bool {
  let v = vec.push(vec.push(vec.push(vec.new(i64), 3), 9), 4);
  let ok = largest(v) == 9;
  vec.drop(v);
  ok
}

// In every list that is not empty, the largest number is one of its numbers.
proc test.largest_is_in_the_list(ref v: vec.Vec(i64)) -> Bool
  where 0 < vec.len(v) {
  0 < times(v, largest(v))
}
```

`vec.fold` goes through a list with a value that it carries along: it begins with 0, and for each `x` the function says what comes next.

The second test has a parameter. It does not say *which* list, but what has to be true for *every* list. `vow test` makes 200 of them, small and large,
with ordinary numbers and with extreme ones, and finds one for which it is false:

```text
ok   largest.vow: test.largest_of_three
FAIL largest.vow: test.largest_is_in_the_list: returned false
  v = [-1]
  case 1 of 200 with seed 0; made smaller in 1 step (17 tried in 0.0 s)
  again: vow test largest.vow --filter test.largest_is_in_the_list --replay 1,2
```

In a list with only negative numbers, `largest` says 0, because that is what it begins with. The list that failed first may have been longer. `vow test` then looks for the
smallest one that fails, and mostly that shows you the reason without any search. The last line runs this one case again.

In other languages this is a library: fast-check for JavaScript, Hypothesis for Python. For types of your own, write
`derive (show, gen)` behind the type, and `free` if it owns something; then tests can have parameters of this type.

## Time, files and chance

A test should give the same result today and tomorrow. But what of a function that looks at the clock? In Vow it says so in its first line, and whoever
calls it can give it another clock:

```vow
import "std/fake.vow";

// What to say depends on the time of day.
proc greeting() -> Str needs time.Clock {
  let hour = i64.rem(i64.div(time.Clock.now(), 3600000000000), 24);
  if hour < 12 { "good morning" } else { "good afternoon" }
}

// Whether that is what it says at this hour.
proc says(hour: i64, ref wanted: Str) -> Bool {
  let c = fake.clock.new(hour * 3600000000000);
  let s = provide time.Clock = fake.clock(c) { greeting() };
  let ok = Str.eq(s, wanted);
  Str.drop(s);
  fake.clock.drop(c);
  ok
}

proc test.morning_ends_at_noon() -> Bool {
  says(11, "good morning") && says(12, "good afternoon")
}
```

- `needs time.Clock` says that `greeting` uses a clock, and `time.Clock.now()` asks it, in billionths of a second since 1970. A proc that calls `greeting` needs one as well, or gives it one.
- `provide time.Clock = fake.clock(c) { .. }` gives one, for what is called between the braces. This clock stands still. `fake.clock.move(c, ns)` moves it, and so does a pause: a test
  of something that waits an hour takes no time.
- `main` gets the real clock, if it says `proc main() needs time.Clock`.

There are such fakes for files, random numbers, the environment, the log and HTTP requests, too: a full disk or a server that is down is one line in a test. They
are in [the library](LIBRARY.md#stdfakevow-and-stdfake_httpvow), and [Services](LANGUAGE.md#510-services) says how to make your own.

## What a program can reach

The compiler also knows which programs touch the world at all, including every library that they use:

```sh
vow effects main.vow
```

```text
main: clock output wait
  clock: main -> time.Clock.now -> time.now -> time.clock -> time.clock_once
  output: main -> std.print -> io.print_str
  wait: main -> time.Clock.sleep -> time.sleep -> time.sleep_until -> time.wait_once
```

This program looks at the clock, prints and may wait. It cannot read a file or open a connection. With the line `allow clock output wait` in `vow.pkg` it
stays that way: a version that reaches more is not accepted, also when it is a dependency that has learned something new. See
[What a program reaches](LANGUAGE.md#44-what-a-program-reaches).

## Everything that can happen

Some mistakes need two things to happen in an unlucky order. For a protocol, a lock or a game you can describe the states and the steps between them, and
[`std/model.vow`](LIBRARY.md#stdmodelvow) goes through all of them. If something is wrong in one, it prints the shortest way there.

Next: [Coming from another language](FROM.md), or [Writing Vow](AGENT_GUIDE.md), which has the whole language on one page.
