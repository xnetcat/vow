### The language and its checkers

- A program can declare a name that a module of the library has, too, if it does not import that module itself. `import "std/fs.vow";`
  with a `path.join` of your own was `E1003`, because `std/fs.vow` imports `std/path.vow`.
- The second checker compares every member of a `rec { .. }` with its text. It did so only for the first one.
- For a name that is declared further down in the file, `E1001` no longer advises to import the module of the library that has one, too.

### The standard library

- The arguments of a checked query, `query.Args(kinds)`, carry the proof that their values have the types `kinds`. Before, `query.Args.args` could be called
  with any values, also outside of `std/query.vow`.
