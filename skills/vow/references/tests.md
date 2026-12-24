# Tests and packages

A test is a `proc test.NAME(..) -> Bool` (`true` passes). `vow test FILE...` runs those of each file (without files: of the
current package), each in its own process; one that passed and can only pass again is `(unchanged)` (`--rerun` runs it). With parameters it has
to hold for all values: 200 are made, and the smallest that fails is shown, with a line to run it again. Prefer that where you can.

```vow
import "std/fake.vow";
import "std/gen.vow";
type Even { even(n: i64) where even: i64.rem(n, 2) == 0 } derive (show, gen)   // a linear type: `free` too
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

**Services.** `needs S` after the result type says what a proc asks of the world: `fs.Files`, `time.Clock`, `random.Random`, `env.Env`, `log.Logger`,
`http.Web`, or your own `service S { op(x: i64) -> i64 = real }`. Its callers need `S` too (E1050), up to a `provide`, or to `main`, which gets the
real operations. `std/fake.vow` has fakes (`http.Web`: `std/fake_http.vow`); `provide S { op(x) => e } { .. }` writes one in place.

```sh
vow new app                        # vow.pkg, app.vow, main.vow, tests.vow
vow add geom --path ../geom        # or --git https://host/geom.git --rev <40 hex digits>
vow fetch                          # after editing vow.pkg by hand
vow effects main.vow               # what it and each package reach: files, network, clock, ..
```

`allow output clock` after `version` in `vow.pkg` refuses a program that reaches more; after a `dep` it limits that package.
`import "other.vow";` is relative to the importing file; `import "pkg:NAME/file.vow";` names a dependency. All names share
one flat namespace (write `geom.area`), so in a package `app` every name of an imported file starts with `app.` (E4027):
`fn app.parse(..)`. `extern proc p(a: i64, ref s: Str) -> Unit = "module" "name";` imports a host function (WebAssembly only); the host
can call `export fn`/`export proc`, and a module of these alone needs no `main`.

`vow build prog.vow --target wasm --loader` writes `prog.wasm` and beside it `vow.js`, which runs it in Node, Bun, Deno or a page:
`const app = await loadVow(readFile("prog.wasm")); await app.main(); app.exports.f(1);` ([A module for JavaScript](https://xnetcat.github.io/vow/docs/web.md#a-module-for-javascript)).
