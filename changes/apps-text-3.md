### Fixed

- `vproto`: a message that comes in pieces is refused if one of them is cut off. Two such pieces were joined, and could be a good message together.
- `vproto` reads `import "dep\x2eproto";` and `import "dep" ".proto";`, and a file that is named in two ways is read once.
- `vps -u --pid 1` and `vps -u -p 1` show the process in the form `u`, as `ps` does; `--pid` was taken for a user.
