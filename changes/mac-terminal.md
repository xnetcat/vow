### The library

- `pty.start` on macOS: what a program wrote last is still there when nobody has read it half a second after its end. The system threw it away. There the program ends when it was read,
  and `p.over` is not true yet when a program has only closed its terminal.
- `pty.finish` on macOS comes back when nobody has read what a shell wrote. It waited for ever.
- New names, which no program can declare any more (`E1003`): `pty.begin` and `pty.loses_unread`.
