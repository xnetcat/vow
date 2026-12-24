# Tests and packages

A test is a `proc` with no parameters returning `Bool` (`true` passes). `vow test FILE...` runs the
`test.*` of each file (without files: those of the current package), each in its own process.

```vow
fn double(x: i64) -> i64 { x + x }
proc test.double_of_two() -> Bool { double(2) == 4 }
proc test.double_wraps() -> Bool { double(9223372036854775807) == -2 }
```

```sh
vow new app                        # vow.pkg, app.vow, main.vow, tests.vow
vow add geom --path ../geom        # or --git https://host/geom.git --rev <40 hex digits>
vow fetch                          # after editing vow.pkg by hand
```

`import "other.vow";` is relative to the importing file; `import "pkg:NAME/file.vow";` names a
dependency. All names share one flat namespace (write `geom.area`); every name a package declares
starts with the package's name. Details in [The reference](https://xnetcat.github.io/vow/docs/reference.md).

`extern proc p(a: i64, ref s: Str) -> Unit = "module" "name";` imports a host function (WebAssembly
only); `export fn`/`export proc` is callable by the host.
