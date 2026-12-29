# Cookbook

Thirty short programs for common tasks. Each is complete: copy it into a file with the name in its first line and run it. Where a program needs arguments or input, the
lines after `$` are what to type, and under them stands what is printed. Tests run all of it.

[Files and command line](#files-and-the-command-line) · [Text and data](#text-and-data) · [Network](#network) · [Threads](#threads) · [Tests](#tests) ·
[Proofs](#proofs) · [Pages](#pages)

## Files and the command line

### Read a file line by line

```vow
// number.vow
import "std/fs.vow";

proc number(ref path: Str) -> io.Done {
  let h = fs.open(path)?;
  loop (r: io.Reader = io.reader(h), n: i64 = 1) -> io.Done {
    match io.read_line(r) {
      line(r, s) => { print_line($"{n}: {s}"); Str.drop(s); continue(r, n + 1) }
      end(r) => { io.close_reader(r); break(io.Done.ok) }
      error(r, code) => { io.close_reader(r); break(io.Done.error(code)) }
    }
  }
}

proc main() -> i64 {
  match number("poem.txt") {
    ok => 0,
    error(code) => { io.eprint_line($"poem.txt: {io.message(code)}"); 1 }
  }
}
```

```text
$ printf 'roses\nviolets\n' > poem.txt
$ vow run number.vow
1: roses
2: violets
```

`fs.read(path)` gives a whole file as one text, which is shorter when the file is small.

### Write a file

```vow
// save.vow
import "std/fs.vow";

// Nobody ever sees half of the file: it is written beside the old one and then takes its name.
proc save(ref path: Str, ref s: Str) -> io.Done {
  let new = $"{path}.new";
  fs.write(new, s)?;
  fs.rename(new, path)?;
  Str.drop(new);
  io.Done.ok
}

proc main() -> i64 {
  match save("notes.txt", "milk\nbread\n") {
    ok => 0,
    error(code) => { io.eprint_line(io.message(code)); 1 }
  }
}
```

```text
$ vow run save.vow
$ cat notes.txt
milk
bread
```

`fs.append_text(path, s)` adds to the end of a file.

### Read arguments, with `--help`

```vow
// greet.vow
import "std/args.vow";

proc main() -> i64 {
  let p = args.program("greet", "Says hello.");
  let added(p, times) = args.number(p, "times", "t", "N", 1, 9, "How often.");
  let p = args.preset(p, "1");
  let added(p, loud) = args.flag(p, "loud", "l", "With an exclamation mark.");
  let added(p, name) = args.positional(p, "NAME", "Whom to greet.");
  match args.read(p) {
    stop(status) => status,
    ok(r) => {
      let who = args.or(r, name, "");
      let end = if args.has(r, loud) { "!" } else { "." };
      for i in 0..args.int(r, times, 1) { print_line($"Hello {who}{end}") }
      Str.drop(who);
      Str.drop(end);
      args.free_result(r);
      0
    }
  }
}
```

```text
$ vow run greet.vow -- --times 2 -l Ada
Hello Ada!
Hello Ada!
```

`env.args()` in `std/env.vow` gives the bare arguments.

### Read the standard input

```vow
// sum.vow
import "std/io.vow";
import "std/text.vow";

proc main() -> i64 {
  let ok(s) = io.read_stdin() else { error(code) => 1 };
  let lines = text.to_vec(text.lines(s));
  Str.drop(s);
  print_line(vec.fold(lines, 0, fn(sum, ref l) => sum + option.or(text.parse_i64(l), 0)));
  vec.free_all(lines, Str.drop);
  0
}
```

```text
$ printf '3\n4\nx\n' | vow run sum.vow
7
```

### List a directory

```vow
// sizes.vow
import "std/fs.vow";

proc main() -> i64 {
  let ok(names) = fs.list("shop") else { error(code) => { io.eprint_line(io.message(code)); 1 } };
  let names = text.to_vec(text.sort(names));
  vec.each(names, proc(i, ref name) => {
    let path = fs.join("shop", name);
    match fs.metadata(path) {
      ok(kind, size, mode, changed) => print_line(if kind == fs.directory() { $"{name}/" } else { $"{name} {size}" }),
      error(code) => Unit.unit,
    };
    Str.drop(path);
  });
  vec.free_all(names, Str.drop);
  0
}
```

```text
$ mkdir -p shop/old && printf 'tea' > shop/goods
$ vow run sizes.vow
goods 3
old/
```

## Text and data

### Split and join text

```vow
// fields.vow
import "std/text.vow";

proc main() {
  let line = "ada, bob ,cy";
  let parts = text.to_vec(text.split(line, ","));
  let names = vec.fold(parts, text.List.nil, fn(l, ref p) => text.List.cons(text.trim(p), l));
  vec.free_all(parts, Str.drop);
  let names = text.reverse(names);
  print_line(text.join(names, " and "));
  text.drop_list(names);
  Str.drop(line);
}
// prints: ada and bob and cy
```

### Count words

```vow
// words.vow
import "std/map.vow";
import "std/sort.vow";
import "std/text.vow";

proc main() {
  let words = text.to_vec(text.words("the cat and the dog and the bird"));
  let counts = vec.fold(words, map.new(i64), fn(m, ref w) => map.update(m, w, 0, fn(n) => n + 1));
  vec.free_all(words, Str.drop);
  // A map has no order: sort the keys.
  let keys = map.fold(counts, vec.new(Str), fn(v, ref k, ref n) => vec.push(v, Str.clone(k)));
  let keys = sort.vec(keys, sort.str_le);
  vec.each(keys, proc(i, ref k) => print_line($"{k} {map.get(counts, k, 0)}"));
  vec.free_all(keys, Str.drop);
  map.free(counts, fn(n) => Unit.unit);
}
// prints: and 2
// prints: bird 1
// prints: cat 1
// prints: dog 1
// prints: the 3
```

### Sort by two keys

```vow
// people.vow
import "std/sort.vow";

type Person : Own { person(name: Str, age: i64) } derive (free, show)

// Whether `a` may stand before `b`: the oldest first, then by name.
fn before(ref a: Person, ref b: Person) -> Bool {
  if a.age == b.age { sort.str_le(a.name, b.name) } else { b.age < a.age }
}

proc main() {
  let v = vec.push(vec.push(vec.new(Person), Person.person("Cy", 36)), Person.person("Bo", 41));
  let v = sort.vec(vec.push(v, Person.person("Ada", 36)), before);
  vec.each(v, proc(i, ref p) => print_line(p));
  vec.free_all(v, Person.free);
}
// prints: person("Bo", 41)
// prints: person("Ada", 36)
// prints: person("Cy", 36)
```

### Remove duplicates

```vow
// unique.vow
import "std/set.vow";
import "std/text.vow";

type Seen : Own { seen(all: set.Set, out: text.List) }

// Adds a word that was not there.
proc add(s: Seen, ref w: Str) -> Seen {
  let seen(all, out) = s;
  if set.has(all, w) { Seen.seen(all, out) } else {
    Seen.seen(set.add(all, w), text.List.cons(Str.clone(w), out))
  }
}

proc main() {
  let words = text.to_vec(text.words("b a b c a"));
  let s = loop (i: i64 = 0, s: Seen = Seen.seen(set.new(), text.List.nil)) -> Seen where 0 <= i {
    if i < vec.len(words) { continue(i + 1, add(s, words[i])) } else { break(s) }
  };
  let seen(all, out) = s;
  let out = text.reverse(out);
  print_line(text.join(out, " "));
  text.drop_list(out);
  set.free(all);
  vec.free_all(words, Str.drop);
}
// prints: b a c
```

### Find with a regular expression

```vow
// dates.vow
import "std/regex.vow";

proc main() -> i64 {
  let ok(r) = regex.compile("(\\d{4})-(\\d\\d)-(\\d\\d)") else { bad(at, why) => { std.print_line(why); 1 } };
  let s = "from 2026-12-24 to 2027-01-06";
  let all = regex.find_all(r, s);
  print_line($"{vec.len(all)} dates");
  vec.drop(all);
  print_line(regex.replace(r, s, "$3.$2.$1"));
  Str.drop(s);
  regex.free(r);
  0
}
// prints: 2 dates
// prints: from 24.12.2026 to 06.01.2027
```

### Read and write JSON

```vow
// jobs.vow
import "std/json.vow";
import "std/vec.vow";

type Job : Own { job(id: i64, title: Str, tags: vec.Vec(Str)) } derive (free, json)

proc main() {
  let s = "[{\"id\": 7, \"title\": \"tea\", \"tags\": [\"hot\"]}]";
  match json.read(s, proc(ref v) => json.read_vec(v, Job.from_json, Job.free)) {
    ok(jobs) => {
      let jobs = vec.push(jobs, Job.job(8, "cake", vec.new()));
      std.print_line(json.to_str(json.of_vec(jobs, Job.to_json)));
      vec.free_all(jobs, Job.free);
    }
    error(why) => std.print_line(why),
  };
  Str.drop(s);
}
// prints: [{"id":7,"title":"tea","tags":["hot"]},{"id":8,"title":"cake","tags":[]}]
```

For one value and not an array: `json.read(s, Job.from_json)` and `json.write(job, Job.to_json)`. A member that is missing or of another type is an `error` that names it.

### Read CSV

```vow
// orders.vow
import "std/csv.vow";
import "std/fs.vow";

proc total(ref rows: vec.Vec(csv.Row)) -> i64 {
  vec.fold(rows, 0, fn(sum, ref row) => {
    let s = csv.field(row, 1);
    let n = option.or(text.parse_i64(s), 0);
    Str.drop(s);
    sum + n
  })
}

proc main() -> i64 {
  let ok(s) = fs.read("orders.csv") else { error(code) => { io.eprint_line(io.message(code)); 1 } };
  let r = csv.parse(s, ',');
  Str.drop(s);
  match r {
    ok(rows) => { print_line(total(rows)); csv.free_rows(rows); 0 }
    bad(line, why) => { io.eprint_line($"line {line}: {why}"); Str.drop(why); 1 }
  }
}
```

```text
$ printf 'name,amount\n"Tea, green",30\nSalt,12\n' > orders.csv
$ vow run orders.vow
42
```

### Read a TOML file

```vow
// config.vow
import "std/fs.vow";
import "std/toml.vow";

proc show(ref v: toml.Value) {
  let host = toml.member(v, "server", fn(ref s) => toml.str(s, "host", "localhost"));
  match host { some(h) => std.print_line(h), none => print_line("there is no [server]") };
  print_line(toml.int(v, "threads", 4));
}

proc main() -> i64 {
  let ok(s) = fs.read("app.toml") else { error(code) => { io.eprint_line(io.message(code)); 1 } };
  let status = match toml.parse(s) {
    ok(v) => { show(v); toml.free(v); 0 }
    error(e) => { print_line(toml.message(s, e)); 1 }
  };
  Str.drop(s);
  status
}
```

```text
$ printf 'threads = 8\n[server]\nhost = "0.0.0.0"\n' > app.toml
$ vow run config.vow
0.0.0.0
8
```

### Count with dates

```vow
// due.vow
import "std/calendar.vow";

proc main() {
  let bought = calendar.Date.date(2026, 12, 24);
  let due = calendar.add_months(bought, 2);
  print_line(calendar.date_text(due));
  print_line(calendar.day(due) - calendar.day(bought));
}
// prints: 2027-02-24
// prints: 62
```

`time.now()` is the time in nanoseconds since 1970, and `time.rfc3339(ns)` writes it.

### Keep a large value out of the others

```vow
// report.vow
import "std/box.vow";
import "std/vec.vow";

type Report { report(year: i64, first: i64, second: i64, third: i64, fourth: i64) }
// A `Line` takes 16 bytes in the vector. With `all: Report` each would take 48, also the numbers.
type Line : Own { number(n: i64), year(all: box.Box(Report)) }

fn total(ref l: Line) -> i64 {
  match l {
    number(n) => n,
    year(all) => { let r = box.at(all); r.first + r.second + r.third + r.fourth },
  }
}
fn free(l: Line) -> Unit {
  match l { number(n) => Unit.unit, year(all) => { let r = box.take(all); Unit.unit } }
}

proc main() {
  let lines = vec.push(vec.new(Line), Line.number(5));
  let lines = vec.push(lines, Line.year(box.new(Report.report(2024, 10, 20, 30, 40))));
  vec.each(lines, proc(i, ref l) => print_line(total(l)));
  vec.free_all(lines, free);
}
// prints: 5
// prints: 100
```

### Large numbers

```vow
// factorial.vow
import "std/bigint.vow";

proc factorial(n: i64) -> bigint.Int {
  for i in 2..=n with f: bigint.Int = bigint.of(1) {
    let k = bigint.of(i);
    let next = bigint.mul(f, k);
    bigint.free(f);
    bigint.free(k);
    next
  }
}

proc main() {
  let f = factorial(30);
  print_line(bigint.text(f));
  bigint.free(f);
}
// prints: 265252859812191058636308480000000
```

### Random numbers

```vow
// dice.vow
import "std/random.vow";

proc main() -> i64 {
  // `random.seed()` gives another start each time; with a fixed one the throws are always the same.
  let ok(seed) = random.seed() else { error(code) => 1 };
  let same = 42;
  for i in 0..3 with rng: random.Rng = random.from(same) {
    let next = random.below(6, rng);
    print_line(next.value + 1);
    next.rng
  };
  0
}
// prints: 1
// prints: 4
// prints: 4
```

## Network

### Serve an API

```vow
// api.vow
import "std/http.vow";
import "std/json.vow";

type City : Own { city(name: Str, people: i64) } derive (free, json)

proc answer(w: http.Waiting, q: http.Request) -> http.Step {
  let path = http.path(q.target);
  let r = match path {
    "/city" => {
      let c = City.city("Oslo", 717710);
      let body = json.write(c, City.to_json);
      City.free(c);
      http.json(200, body)
    }
    _ => http.text(404, "not found\n"),
  };
  Str.drop(path);
  http.drop_request(q);
  http.Step.go(http.respond(w, r))
}

proc main() -> i64 {
  let ok(l) = net.listen(net.local(8080)) else { error(code) => { io.eprint_line(io.message(code)); 1 } };
  // Four threads answer.
  match http.serve(l, 4, http.limits(), answer) { ok => 0, error(code) => 1 }
}
```

```text
$ vow run api.vow &
$ curl -s http://127.0.0.1:8080/city
{"name":"Oslo","people":717710}
```

### Call an API

```vow
// city.vow
import "std/http.vow";
import "std/json.vow";

type City : Own { city(name: Str, people: i64) } derive (free, json)
type Got : Own { ok(c: City), error(why: Str) }

proc get(ref url: Str) -> Got {
  match http.fetch(url, http.limits()) {
    error(code) => Got.error(tls.message(code)),
    ok(r) => {
      let mk(status, headers, body) = r;
      http.drop_headers(headers);
      let c = if status == 200 { json.read(body, City.from_json) } else { json.As.error($"status {status}") };
      Str.drop(body);
      match c { ok(c) => Got.ok(c), error(why) => Got.error(why) }
    }
  }
}

proc main() -> i64 {
  match get("http://127.0.0.1:8080/city") {
    ok(c) => { print_line($"{c.name} has {c.people} people"); City.free(c); 0 }
    error(why) => { io.eprint_line(why); 1 }
  }
}
```

```text
$ vow run api.vow &
$ vow run city.vow
Oslo has 717710 people
```

`https://` works the same way and checks the certificate. `http.request` sends other methods, headers and a body.

### Talk to a server over TCP

```vow
// ask.vow
import "std/net.vow";

// Sends one line, and gives back the first line of the answer. Nothing waits longer than five seconds.
proc ask(ref host: Str, port: i64, ref line: Str) -> io.Text {
  let limit = 5000000000;
  let h = net.dial(host, port, limit)?;
  net.set_timeouts(h, limit, limit);
  let r = io.reader(h);
  match io.write_back(r, line) {
    error(code) => { io.close_reader(r); io.Text.error(code) }
    ok => match io.read_line_max(r, 1000) {
      line(r, s) => { io.close_reader(r); io.Text.ok(s) }
      end(r) => { io.close_reader(r); io.Text.error(io.reset()) }
      error(r, code) => { io.close_reader(r); io.Text.error(code) }
    }
  }
}

proc main() {
  match ask("localhost", 8080, "GET / HTTP/1.0\r\n\r\n") {
    ok(s) => std.print_line(s),
    error(code) => print_line(io.message(code)),
  }
}
```

```text
$ vow run api.vow &
$ vow run ask.vow
HTTP/1.1 404 Not Found
```

## Threads

### Two calls at the same time

```vow
// both.vow
proc count(from: i64, to: i64) -> i64 {
  for i in from..to with n: i64 = 0 { if i64.rem(i, 7) == 0 { n + 1 } else { n } }
}

proc main() {
  par let a = count(0, 5000000), b = count(5000000, 10000000);
  print_line(a + b);
}
// prints: 1428572
```

### A worker pool

```vow
// pool.vow
import "std/fs.vow";
import "std/task.vow";

proc size(ref path: Str) -> i64 {
  match fs.read(path) { ok(s) => { let n = Str.len(s); Str.drop(s); n }, error(code) => -1 }
}

proc main() {
  let files = vec.push(vec.push(vec.push(vec.new(Str), "a.txt"), "none.txt"), "b.txt");
  // At most four at a time. The results have the order of the files.
  let sizes = task.all(vec.len(files), 4, proc(i) => if 0 <= i && i < vec.len(files) { size(files[i]) } else { -1 });
  vec.each(sizes, proc(i, ref n) => print_line(n));
  vec.drop(sizes);
  vec.free_all(files, Str.drop);
}
```

```text
$ printf 'abc' > a.txt; printf 'defgh' > b.txt
$ vow run pool.vow
3
-1
5
```

### Send results through a channel

```vow
// channel.vow
import "std/chan.vow";

proc work(n: i64, out: chan.Sender(i64)) {
  chan.put(out, n * n);
  chan.close(out);
}

proc main() {
  // Room for four results; who sends a fifth waits.
  let ends(out, all) = chan.new(i64, 4);
  spawn work(3, chan.clone_sender(out));
  spawn work(4, out);
  // `closed` comes when each sender is closed.
  let sum = loop (sum: i64 = 0) -> i64 { match chan.recv(all) { got(n) => continue(sum + n), closed => break(sum) } };
  chan.drop(all);
  print_line(sum);
}
// prints: 25
```

### Share a value between threads

```vow
// shared.vow
import "std/shared.vow";
import "std/task.vow";

proc main() {
  let hits = shared.new(0);
  // Eight threads, each a hundred times. Only one at a time is inside of `shared.use`.
  let done = task.all(8, 8, proc(i) => loop (k: i64 = 0) -> i64 {
    if k < 100 { shared.use(hits, 1, proc(n, more) => shared.Did.did(n + more, 0)); continue(k + 1) } else { break(k) }
  });
  vec.drop(done);
  print_line(shared.read(hits, 0, proc(ref n, x) => n + x));
  shared.drop(hits, proc(n) => Unit.unit);
}
// prints: 800
```

### Give threads one value to read

```vow
// readers.vow
import "std/arc.vow";
import "std/chan.vow";
import "std/vec.vow";

proc longest(words: arc.Arc(vec.Vec(Str)), out: chan.Sender(i64)) {
  let v = arc.at(words);
  chan.put(out, for i in 0..vec.len(v) with most: i64 = 0 { std.max(most, Str.len(v[i])) });
  chan.close(out);
  // The thread that is the last one to do this frees the words.
  arc.free(words, proc(v) => vec.free_all(v, Str.drop));
}

proc main() {
  let words = arc.new(vec.push(vec.push(vec.new(Str), "one"), "three"));
  let ends(out, all) = chan.new(i64, 2);
  // `spawn` lends nothing to a thread, so each gets a handle of its own. The words are there once.
  spawn longest(arc.clone(words), chan.clone_sender(out));
  spawn longest(words, out);
  let sum = loop (sum: i64 = 0) -> i64 { match chan.recv(all) { got(n) => continue(sum + n), closed => break(sum) } };
  chan.drop(all);
  print_line(sum);
}
// prints: 10
```

### Try again, with a time limit

```vow
// again.vow
import "std/task.vow";

// Fails twice, as a server that is just starting would.
proc fetch(try: i64) -> task.Result(i64, i64) { if try < 2 { task.Result.error(111) } else { task.Result.ok(try) } }

proc main() {
  let stop = task.new_for(5000000000);
  // At most five calls. The first wait is 10 milliseconds, each other one twice as long, up to 100.
  let how = task.Again.again(5, 10000000, 100000000);
  let r = task.retry(stop, how, proc(i, ref s) => fetch(i), proc(ref code) => true, proc(code) => Unit.unit);
  match r { ok(try) => print_line($"after {try} failures"), error(code) => print_line("gave up") };
  task.drop(stop);
}
// prints: after 2 failures
```

## Tests

### Test with a clock that does not wait

```vow
// remind.vow
import "std/fake.vow";

// Waits an hour and says when that was over.
proc in_an_hour() -> i64 needs time.Clock {
  time.Clock.sleep(3600000000000);
  time.Clock.now()
}

proc test.an_hour_passes() -> Bool {
  let c = fake.clock.new(5);
  let at = provide time.Clock = fake.clock(c) { in_an_hour() };
  fake.clock.drop(c);
  at == 3600000000005
}
```

```text
$ vow test remind.vow --rerun
ok   remind.vow: test.an_hour_passes
1 passed, 0 failed
```

`main` gets the real clock when it says `proc main() needs time.Clock`.

### Test a full disk

```vow
// backup.vow
import "std/fake.vow";

proc backup(ref s: Str) -> io.Done needs fs.Files {
  fs.Files.write("new", s)?;
  fs.Files.rename("new", "backup")
}

proc test.a_full_disk_keeps_the_old_backup() -> Bool {
  let f = fake.files.new();
  fake.files.write(f, "backup", "old");
  fake.files.fail(f, "new", io.no_space());
  let r = provide fs.Files = fake.files(f) { backup("text") };
  let kept = match fake.files.read(f, "backup") { ok(s) => { let same = Str.eq(s, "old"); Str.drop(s); same }, error(code) => false };
  fake.files.drop(f);
  kept && (match r { ok => false, error(code) => code == io.no_space() })
}
```

### Test with values that are made up

```vow
// reverse.vow
import "std/gen.vow";
import "std/text.vow";

proc reverse(ref s: Str) -> Str {
  loop (i: i64 = Str.len(s), out: Str = "") -> Str where i <= Str.len(s) {
    if 0 < i { continue(i - 1, text.push_byte(out, s[i - 1])) } else { break(out) }
  }
}

// Holds for every text: `vow test` makes 200, and shows the smallest that fails.
proc test.twice_is_the_same(ref s: Str) -> Bool {
  let once = reverse(s);
  let twice = reverse(once);
  let same = Str.eq(s, twice);
  Str.drop(once);
  Str.drop(twice);
  same
}
```

## Proofs

### A number that is always in range

```vow
// percent.vow
// No other `Percent` can be made, so nobody has to test it again.
type Percent { percent(n: i64) where 0 <= n && n <= 100 }

fn percent(n: i64) -> Percent { if n < 0 { Percent.percent(0) } else if 100 < n { Percent.percent(100) } else { Percent.percent(n) } }

proc main() {
  let bar = Array.new(101, 0);
  let p = percent(250);
  let bar = Array.set(bar, p.n, 1);
  print_line(bar[100]);
  Array.drop(bar);
}
// prints: 1
```

### Search in a sorted array

```vow
// search.vow
type Found(n: i64) { at(i: i64) where 0 <= i && i < n, missing }

proc search(n: i64, ref a: Array(i64, n), key: i64) -> Found(n) where 0 <= n {
  loop (lo: i64 = 0, hi: i64 = n) -> Found(n) where 0 <= lo, lo <= hi, hi <= n {
    if lo == hi { break(Found.missing()) } else {
      let mid = lo + i64.div(hi - lo, 2);
      if a[mid] == key { break(Found.at(mid)) }
      else if a[mid] < key { continue(mid + 1, hi) }
      else { continue(lo, mid) }
    }
  }
}

proc main() {
  let a = Array.set(Array.set(Array.new(3, 1), 1, 5), 2, 9);
  match search(a, 9) { at(i) => print_line($"{a[i]} is at {i}"), missing => print_line("missing") };
  Array.drop(a);
}
// prints: 9 is at 2
```

## Pages

### A page with a button

```vow
// tea.vow
import "std/ui.vow";

type Cups : Own { cups(n: i64) } derive (free)
type Msg { more }

fn view(ref c: Cups) -> html.Node(Msg) {
  let e = html.add(Msg, html.el("main"), html.number(Msg, html.el("p"), c.n));
  html.add(e, html.on(Msg, html.label("button", "One more"), "click", Msg.more))
}

proc init(ref data: Str, ref url: Str) -> ui.Step(Cups, Msg) { ui.done(Cups.cups(0)) }

proc update(c: Cups, m: Msg, ref input: ui.Input) -> ui.Step(Cups, Msg) {
  match c { cups(n) => ui.done(Cups.cups(n + 1)) }
}

export proc page.start(data: Str, url: Str) -> ui.Page(Cups, Msg) { ui.start(data, url, init) }
export proc page.step(p: ui.Page(Cups, Msg), event: Str) -> ui.Page(Cups, Msg) { ui.step(p, event, update, view) }
export proc page.stop(p: ui.Page(Cups, Msg)) { ui.stop(p, Cups.free) }
```

```sh
vow build tea.vow --target web -o tea --title Tea
python3 -m http.server --directory tea        # and open http://localhost:8000
```

[A page](WEB.md) has forms, requests and the server.
