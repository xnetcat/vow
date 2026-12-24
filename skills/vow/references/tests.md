# Tests and packages

A test is a `proc` with no parameters returning `Bool` (`true` passes). `vow test FILE...` runs the
`test.*` of each file (without files: those of the current package), each in its own process.

```vow
import "std/fake.vow";

proc save(ref path: Str, ref s: Str) -> io.Done needs fs.Files {
  fs.Files.write(path, s)?;
  fs.Files.append("log", path)
}
proc test.full_disk() -> Bool {
  let f = fake.files.new();
  fake.files.fail(f, "a", io.no_space());
  let r = provide fs.Files = fake.files(f) { save("a", "text") };
  let logged = fake.files.exists(f, "log");
  fake.files.drop(f);
  match r { ok => false, error(code) => code == io.no_space() && !logged }
}
```

**Services.** `needs S` after the result type says what a proc asks of the world: `fs.Files`, `time.Clock`, `random.Random`, `env.Env`,
`log.Logger`, `http.Web`, or your own `service S { op(x: i64) -> i64 = real }`. Its callers need `S` too (E1050), up to a `provide`, or to `main`,
which gets the real operations. `std/fake.vow` has a fake of each (`http.Web`: `std/fake_http.vow`); `provide S { op(x) => e } { .. }` writes one in place.

```sh
vow new app                        # vow.pkg, app.vow, main.vow, tests.vow
vow add geom --path ../geom        # or --git https://host/geom.git --rev <40 hex digits>
vow fetch                          # after editing vow.pkg by hand
```

`import "other.vow";` is relative to the importing file; `import "pkg:NAME/file.vow";` names a dependency. All names share
one flat namespace (write `geom.area`); every name a package declares starts with the package's name. Details in
[The reference](https://xnetcat.github.io/vow/docs/reference.md).

`extern proc p(a: i64, ref s: Str) -> Unit = "module" "name";` imports a host function (WebAssembly
only); `export fn`/`export proc` is callable by the host.
