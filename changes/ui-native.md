### The standard library

- `std/ui/picture.vow` draws an interface of `std/ui/` as a picture, without a browser: `picture.of(state, show, width, height, scale, dark, letters)`
  and `picture.png`. With the typeface of the library (`face.built`) the pixels are the same on every system, so a test can compare a checksum.
  `std/ui/fonts.vow` reads the TrueType typefaces that are installed.
- `std/ui/layout.vow`: the layout of the controls, for any screen that says how large a text is.
