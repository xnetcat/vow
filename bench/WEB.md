# A page in the browser

The table of js-framework-benchmark: 1,000 rows with a number and a label are made, replaced, changed,
chosen, swapped, removed. Every page has the same document and does the same nine things.

- **vow**: `web/rows.vow` with `std/ui.vow`, as `vow build --target web` writes it.
- **vanilla**: `web/vanilla.js`, written by hand: one listener, a row copied from a template, each change made
  directly in the document.
- **react**, **preact**: `web/react.js`, with rows that are skipped when they did not change (`memo`) and handlers
  that stay the same. The files are the ones in the package, in their production form.
- **vow, difference in JavaScript**: an experiment, see below.

## How to run it

```sh
vow build bench/web/rows.vow --target web -o target/bench/web/site --base /site/
vow build bench/web/rows_frame.vow --target wasm -o target/bench/web/rows_frame.wasm     # only for the experiment
node bench/web/run.mjs target/bench/web --modules DIR --rounds 10
```

It needs a Chromium in the cache of Playwright, or its path in `VOW_BROWSER`, and downloads nothing. `DIR` is a
`node_modules` with `react-dom` or `preact`; without `--modules` the frameworks are left out. The times are from
the browser's own trace of its main thread, as js-framework-benchmark takes them, but without slowing the
processor down. The pages take turns; three rounds before the measured ones warm them up, and the garbage
collector runs before each measurement.

## Results

10 rounds, Chromium without a window, on a machine with 12 threads that other programs used fully at the same time (load over 30).
So the first number is the lower quartile, and the median in parentheses shows how much was
noise. Differences below a quarter say nothing here.

Script, ms: what runs in JavaScript and WebAssembly from the click on, with its calls into the document.

| | vow | vanilla | vow, difference in JavaScript | react 19.3.0 | preact 10.29.1 |
|---|--:|--:|--:|--:|--:|
| create 1,000 rows | 12.9 (17.5) | 8.7 (10.4) | 10.9 (16.7) | 36.0 (52.8) | 72.5 (124.1) |
| replace 1,000 rows | 29.8 (36.0) | 16.3 (17.6) | 35.6 (44.3) | 46.9 (62.4) | 72.3 (87.3) |
| update every 10th of 1,000 | 4.0 (5.2) | 0.8 (0.9) | 4.7 (6.0) | 5.3 (6.1) | 7.4 (9.1) |
| select a row of 1,000 | 3.6 (6.5) | 0.5 (0.5) | 4.2 (5.8) | 2.1 (4.6) | 3.5 (11.6) |
| swap two of 1,000 | 5.7 (8.7) | 0.6 (1.1) | 4.6 (5.1) | 16.6 (17.4) | 3.9 (5.2) |
| remove one of 1,000 | 4.8 (10.2) | 0.6 (1.2) | 5.9 (21.0) | 4.9 (6.5) | 5.7 (12.0) |
| append 1,000 to 1,000 | 15.0 (16.4) | 7.0 (7.8) | 15.4 (27.9) | 33.1 (68.0) | 48.9 (66.1) |
| clear 1,000 rows | 8.2 (14.1) | 8.0 (19.1) | 8.4 (10.6) | 18.3 (21.1) | 13.6 (17.2) |
| create 10,000 rows | 139.1 (174.8) | 95.7 (163.7) | 153.1 (188.9) | 672.1 (750.7) | 444.7 (690.2) |

Script, layout and painting, ms:

| | vow | vanilla | vow, difference in JavaScript | react 19.3.0 | preact 10.29.1 |
|---|--:|--:|--:|--:|--:|
| create 1,000 rows | 132.0 (184.6) | 108.6 (122.5) | 95.2 (163.0) | 158.3 (170.9) | 232.9 (311.2) |
| replace 1,000 rows | 153.0 (184.4) | 107.8 (127.9) | 124.1 (134.9) | 119.9 (164.4) | 153.3 (171.5) |
| update every 10th of 1,000 | 44.8 (49.3) | 27.8 (35.1) | 47.7 (52.3) | 40.8 (46.0) | 46.3 (50.6) |
| select a row of 1,000 | 3.6 (6.6) | 0.5 (0.6) | 4.3 (5.8) | 2.2 (4.6) | 3.6 (11.6) |
| swap two of 1,000 | 24.0 (26.1) | 17.3 (20.6) | 22.3 (26.3) | 89.1 (95.3) | 21.6 (33.1) |
| remove one of 1,000 | 28.7 (40.9) | 27.0 (37.7) | 35.8 (90.8) | 29.7 (42.1) | 32.5 (54.8) |
| append 1,000 to 1,000 | 182.3 (205.2) | 113.7 (169.0) | 105.7 (128.8) | 149.5 (213.4) | 154.8 (173.3) |
| clear 1,000 rows | 8.9 (14.6) | 8.3 (19.7) | 9.3 (11.8) | 18.8 (21.7) | 14.4 (20.9) |
| create 10,000 rows | 1015.9 (1260.8) | 1079.5 (1448.3) | 1021.3 (1100.9) | 1687.4 (1766.3) | 1312.3 (1580.3) |

| | vow | vanilla | vow, difference in JavaScript | react 19.3.0 | preact 10.29.1 |
|---|--:|--:|--:|--:|--:|
| memory when ready, KiB | 578 | 451 | 566 | 1594 | 607 |
| memory with 1,000 rows, KiB | 831 | 736 | 1252 | 5638 | 3073 |
| size, KiB | 102 | 3 | 121 | 651 | 30 |
| size, gzip, KiB | 32 | 1 | 37 | 117 | 12 |

Memory is JavaScript's heap and the WebAssembly memory. React's files are not minified in the
package, so a bundler would make them smaller than what is written here; how much was not measured.

## What they say

**Where Vow loses.** To the page written by hand it loses in every row but `clear`. A small change costs 3.6 to
5.7 ms against 0.5 to 0.8 ms, five to ten times as much: `view` describes all 1,000 rows again, and the
description is compared with the one before, while the page by hand goes straight to the row. That cost grows with what is shown and
not with what changed, so a page with 10,000 rows on it would miss frames; show fewer at a time. Making many rows costs
one and a half times to twice the script. Choosing a row is also slower than in React, which skips the rows that did
not change without describing them again. The page is larger than Preact's: 32 KiB against 12.

**Where it wins.** Against React and Preact it makes rows with a fifth to two thirds of their script, swaps with a
third of React's, and holds 1,000 rows in a sixth or a quarter of the memory. With layout and painting,
which are most of the time and the same for all, the differences mostly disappear.

**The difference in Vow or in JavaScript.** Something has to compare the new page with the one that is shown. Both ways were built. In
Vow, `ui.children` compares two strings in the program's memory and gives the changes to `web/vow-ui.js` as
words of 8 bytes; in the experiment (`web/rows_frame.vow`, `web/jsdiff.js`) the program gives the whole
description and JavaScript compares. The times are the same within the noise, in either direction. It stays in Vow: that code is
checked to stay inside of its memory and to end, only the changes cross the border, there is no second copy of the
page in JavaScript (see the memory), and the experiment leaves out taking over a server's page and the live values of fields,
which would make it slower and larger.

The WebAssembly comes from the compiler of this commit. A `view` that skips parts that did not change would help the small
changes most, and does not exist yet.
