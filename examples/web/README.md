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

# Work in the background of a page: queens

`queens.vow` counts in how many ways n queens can stand on a board so that none attacks another. That takes from
nothing to minutes, and is done by threads, so the page shows how far they are and answers all the time; `Cancel` ends
them. The file has the page and its server:

```
vow build examples/web/queens.vow --target web -o out/queens --title "Queens" --style examples/web/queens.css
vow run examples/web/queens.vow -- out/queens 8080
```

`python3 -m http.server` is not enough here: browsers let threads share memory only on a page that comes with two
headers, which `std/site.vow` sends (docs/WEB.md, "Work in the background").
