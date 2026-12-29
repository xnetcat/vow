### The compiler and the tools

- `vsed -i`, `vreplace`, `vdiff --apply`, `vtoml` and `vproto -o` read and replace a file in its open directory. A link that somebody else puts into a
  directory while `vreplace` goes through it, or into a name from a patch of `vdiff`, is not followed.
- `vreplace` does not read a `.gitignore` or `.ignore` that is a link.
- Outside Linux these tools are `Permission denied` for a file in a directory that may be passed through but not be read.
