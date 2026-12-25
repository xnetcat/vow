### The compiler and the tools

- `vow run --window FILE` and `vow build --window FILE` give a page of `std/ui/` a window of its own on macOS and Linux (ARM64 and
  x86-64), without a change to the program, without a browser and without a package that has to be installed. On Linux it speaks Wayland or X11. [`docs/UI.md`](../docs/UI.md#windows) says what works there. On macOS a screen reader can read and use it. A script (`VOW_WINDOW=FILE`) works such a program in tests.
- The kind `window` for the `allow` of a package. `--window` needs it, because a window connects to addresses, reads and writes files, uses the clipboard and starts other
  programs. `vow effects --window FILE` shows it.

### The standard library

- `std/ui/picture.vow` draws an interface of `std/ui/` as a picture, without a browser: `picture.of(state, show, width, height, scale, dark, letters)`
  and `picture.png`. With the typeface of the library (`face.built`) the pixels are the same on every system, so a test can compare a checksum.
  `std/ui/fonts.vow` reads the TrueType typefaces that are installed.
- `std/ui/layout.vow`: the layout of the controls, for any screen that says how large a text is.
