# Tests and packages

A test is a `proc test.NAME(..) -> Bool`. `vow test FILE..` runs those of each file, without a file those of the package. With parameters it has to hold for all values: 200 are
made, and the smallest that fails is shown. Imports of the file to test are relative to the importing file: `import "../lib.vow";`.

```vow
import "std/fake.vow";
import "std/gen.vow";
type Even { even(n: i64) where even: i64.rem(n, 2) == 0 } derive (show, gen)   // an owned type: `free` too
proc test.half(e: Even) -> Bool where 0 <= e.n { 2 * i64.div(e.n, 2) == e.n }

proc save(ref path: Str, ref s: Str) -> io.Done needs fs.Files {
  fs.Files.write(path, s)?;
  fs.Files.append("log", path)
}
proc test.full_disk() -> Bool {
  let f = fake.files.new();
  fake.files.fail(f, "a", io.no_space());
  let r = provide fs.Files = fake.files(f) { save("a", "text") };
  fake.files.drop(f);
  match r { ok => false, error(code) => code == io.no_space() }
}
```

**Services.** `needs S` after the result type says what a proc asks of the world: `fs.Files`, `time.Clock`, `random.Random`, `env.Env`, `log.Logger`, `http.Web`, or your own
`service S { op(x: i64) -> i64 = real }`. Its callers need `S` too (E1050), up to a `provide` or to `main`, which gets the real one. `std/fake.vow` has fakes: `fake.clock.new(0)`,
`fake.clock.move(c, ns)`, `provide time.Clock = fake.clock(c) { .. }`. `provide S { op(x) => e } { .. }` writes one in place.

```sh
vow new app                        # vow.pkg, app.vow, main.vow, tests.vow
vow add geom --path ../geom        # or --git https://host/geom.git --rev <40 hex digits>
vow effects main.vow               # what it and each package reach: files, network, clock, ..
```

`import "pkg:geom/area.vow";` names a dependency. A line `allow output clock` in `vow.pkg` refuses a program that reaches more. For JavaScript there are `export fn`, and `extern proc p(a: i64, ref s: Str) -> Unit = "module" "name";`
for a function of the host ([A module for JavaScript](https://xnetcat.github.io/vow/docs/web.md#a-module-for-javascript)).
