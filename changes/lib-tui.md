### The standard library

- `std/tui.vow`: the interfaces of `std/ui/` fill a terminal. The same `init`, `update` and `show` as for a page, with the keyboard, the mouse, scrolling, layers and colours; only cells that changed
  are written. A text cannot give orders to the terminal. `docs/TERMINAL.md` shows how to use it and what follows.
- `std/process.vow` starts programs: arguments that no shell reads, pipes, pipelines, signals, time limits. Every child is waited for once, or the program does not check.
- `std/term.vow`: keys with their modifiers (also the kitty protocol), the mouse, pasted text, the size and the colours of a terminal, which is what it was after every end of the program, `kill -9` too (on macOS unless the program leads its session).
- `std/prompt.vow`: `ask`, `secret`, `confirm`, `choose` and `spinner` for scripts.
- `std/pty.vow` runs a program behind a terminal of its own, and `std/vt.vow` says what is on the screen after some bytes: tests of programs that draw.
- `examples/tui/`: a process viewer, a file manager and a chat.

### Tools

- `vow effects` and `allow` know the kind `programs`: starting programs, sending them signals and ending this one.
