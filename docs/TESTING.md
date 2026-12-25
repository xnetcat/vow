# Tests

A test is a `proc` whose name begins with `test.` and whose result is `true` when all is well. It stands beside what it tests or in a file of its own:

```vow
fn double(x: i64) -> i64 { x + x }

proc test.double_of_two() -> Bool { double(2) == 4 }
```

```sh
vow test                # all tests of the package
vow test numbers.vow    # those of one file
```

Each test runs as a program of its own, so one that hangs does not stop the others. A test that passed is not run again until something it uses has changed
(`--rerun` runs all).

## Tests with parameters

A test with a parameter has to be true for every value. `vow test` makes 200 values, small, large and extreme. Here the first test passes and the second finds a mistake:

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

`vec.fold` goes through a list with a value that it carries along: it begins with 0, and the function says what comes next for each `x`.

```text
ok   largest.vow: test.largest_of_three
FAIL largest.vow: test.largest_is_in_the_list: returned false
  v = [-1]
  case 1 of 200 with seed 0; made smaller in 1 step (17 tried in 0.0 s)
  again: vow test largest.vow --filter test.largest_is_in_the_list --replay 1,2
```

In a list of negative numbers `largest` gives 0, because it begins with 0. The list that failed first may have been longer: `vow test` looks for the smallest one that
fails. The last line runs this one case again.

For types of your own write `derive (show, gen)` after the type, and `free` if it owns something.

## Time, files and chance

A function that asks for the time says so after `needs`, and a test gives it another clock:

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

- `needs time.Clock` says that `greeting` uses a clock. `time.Clock.now()` asks it, in billionths of a second since 1970. A proc that calls `greeting` needs one too, or
  gives it one.
- `provide time.Clock = fake.clock(c) { .. }` gives one to what is called between the braces. It stands still. `fake.clock.move(c, ns)` moves it, and so does a pause, so
  testing something that waits an hour takes no time.
- `main` gets the real clock when it says `proc main() needs time.Clock`.

There are fakes for files, random numbers, the environment, the log and HTTP requests, too, so a full disk or a server that is down is one line in a test:
[the library](LIBRARY.md#stdfakevow-and-stdfake_httpvow). [Services](LANGUAGE.md#510-services) says how to make your own.

## What a program can reach

`vow effects` lists what a program and its libraries do with the world:

```sh
vow effects main.vow
```

```text
main: clock output wait
  clock: main -> time.Clock.now -> time.now -> time.clock -> time.clock_once
  output: main -> std.print -> io.print_str
  wait: main -> time.Clock.sleep -> time.sleep -> time.sleep_until -> time.wait_once
```

This one looks at the clock, prints and may wait. It cannot read a file or open a connection. With the line `allow clock output wait` in `vow.pkg` a version that
reaches more is not accepted, also when a dependency changed. See [What a program reaches](LANGUAGE.md#44-what-a-program-reaches).

## Threads, and orders of events

`vow test FILE --schedules 1000` runs a test in many orders of its threads, and shows a deadlock or a wrong result step by step ([Threads](THREADS.md)).

For a protocol, a lock or a game you can write down the states and the steps between them. [`std/model.vow`](LIBRARY.md#stdmodelvow) goes through all of them and
prints the shortest way to a wrong one.
