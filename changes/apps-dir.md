### The standard library

- `dir.read_link_name` says where a link in an open directory leads (`fs.read_link_at_once`), on Linux, macOS, Windows, WASI and in a page.
- On macOS a native program passes through a directory that may be passed through but not be read, as on Linux.

### The compiler and the tools

- `vsed -i`, `vreplace`, `vdiff --apply`, `vtoml` and `vproto -o` read and replace a file in its open directory. A link that somebody else puts into a
  directory while `vreplace` goes through it, or into a name from a patch of `vdiff`, is not followed.
- `vreplace` and `vdiff --apply` keep at most 24 directories open, however deep or large the tree.
- `vreplace` does not read a `.gitignore` or `.ignore` that is a link.
- On Windows these tools are `Permission denied` for a file in a directory that may be passed through but not be listed.
