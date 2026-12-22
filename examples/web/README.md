# Vow in the browser: a cellular automaton

`automaton.vow` computes an elementary cellular automaton. The page (`index.html`)
only passes four numbers and paints the rows of text the program hands back, through
`web/vow.js` (documented at the top of that file).

Build the module (from the repository root) and serve the repository over HTTP,
because browsers will not fetch a `.wasm` from `file://`:

```
cargo build -p vow-cli && target/debug/vow build examples/web/automaton.vow --target wasm -o examples/web/automaton.wasm && python3 -m http.server 8000
```

Then open <http://localhost:8000/examples/web/>. The `.wasm` is not committed.
