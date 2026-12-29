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

The WebAssembly comes from the compiler of this commit.

## Parts that are drawn again only when they change

`web/rows_parts.vow` is `web/rows.vow` with [`std/ui/parts.vow`](../docs/WEB.md#parts-that-are-drawn-again-only-when-they-change): each row is a part, and one whose value is the
same is neither described nor compared.

```sh
vow build bench/web/rows.vow --target web -o target/bench/web/site --base /site/
vow build bench/web/rows_parts.vow --target web -o target/bench/web/parts --base /parts/
node bench/web/run.mjs target/bench/web --modules DIR --only vow,parts,vanilla,react --rounds 8 --cpu
```

8 rounds on 29 December 2026 on a machine with 8 threads and a load of 5 to 8. With `--cpu` the time counts in which the main thread was running. Lower quartile, median in parentheses.

Script, ms:

Script, ms: lower quartile (median)
| | vow | vow, parts | vanilla | react 19.3.1 |
|---|--:|--:|--:|--:|
| create 1,000 rows | 16.9 (17.2) | 16.3 (21.7) | 6.7 (7.1) | 25.3 (29.4) |
| replace 1,000 rows | 24.2 (35.1) | 24.0 (28.4) | 14.6 (15.6) | 41.9 (55.2) |
| update every 10th of 1,000 | 9.1 (10.5) | 3.1 (3.7) | 0.6 (1.3) | 4.8 (8.9) |
| select a row of 1,000 | 6.2 (8.3) | 2.0 (3.1) | 0.8 (1.3) | 1.9 (2.7) |
| swap two of 1,000 | 5.4 (5.8) | 2.9 (4.0) | 0.7 (0.7) | 23.9 (31.6) |
| remove one of 1,000 | 6.5 (10.2) | 3.9 (6.7) | 0.6 (0.6) | 2.5 (3.5) |
| append 1,000 to 1,000 | 21.8 (22.3) | 14.5 (15.6) | 6.0 (6.9) | 30.4 (57.0) |
| clear 1,000 rows | 7.5 (8.5) | 7.0 (8.8) | 8.4 (17.5) | 18.7 (19.1) |
| create 10,000 rows | 131.0 (145.2) | 123.9 (146.0) | 73.1 (87.3) | 392.2 (525.5) |

Script, layout and painting, ms:

| | vow | vow, parts | vanilla | react 19.3.1 |
|---|--:|--:|--:|--:|
| create 1,000 rows | 102.6 (120.7) | 102.6 (117.1) | 91.8 (106.2) | 117.3 (130.1) |
| replace 1,000 rows | 120.8 (152.4) | 123.5 (141.4) | 96.0 (103.3) | 160.1 (169.4) |
| update every 10th of 1,000 | 38.2 (48.7) | 31.5 (34.1) | 30.3 (37.3) | 42.8 (45.1) |
| select a row of 1,000 | 6.2 (8.3) | 2.5 (3.2) | 0.9 (1.3) | 2.0 (2.7) |
| swap two of 1,000 | 22.4 (30.6) | 21.6 (42.8) | 17.2 (20.9) | 148.3 (160.5) |
| remove one of 1,000 | 26.6 (34.4) | 26.8 (29.6) | 30.6 (36.0) | 23.3 (27.8) |
| append 1,000 to 1,000 | 128.5 (140.5) | 124.5 (144.0) | 107.9 (132.0) | 146.1 (184.0) |
| clear 1,000 rows | 8.3 (9.1) | 7.5 (9.4) | 8.9 (18.0) | 19.2 (20.0) |
| create 10,000 rows | 957.1 (995.0) | 892.2 (939.9) | 731.4 (862.3) | 1133.1 (1385.1) |

| | vow | vow, parts | vanilla | react 19.3.1 |
|---|--:|--:|--:|--:|
| memory when ready, KiB | 604 | 605 | 430 | 1571 |
| memory with 1,000 rows, KiB | 867 | 867 | 715 | 5591 |
| size, KiB | 124 | 133 | 3 | 651 |
| size, gzip, KiB | 39 | 42 | 1 | 117 |

A small change costs a third to a little over a half of the script that it costs without parts, and three to six times what it costs by hand: `view` still goes through all 1,000 rows and hashes
each. Removing a row takes React less. The page is 9 KiB larger, 3 KiB with gzip.

Size of the module in bytes, built with the compiler before `std/ui/parts.vow` and with the one that has it. `examples/webapp` uses parts now, the others do not:

| | before | after |
|---|--:|--:|
| `bench/web/rows.vow` | 85,194 | 86,228 |
| `bench/web/rows_kit.vow` | 168,606 | 168,605 |
| `examples/web/queens.vow` | 119,453 | 120,227 |
| `examples/webapp/browser.vow` | 291,941 | 306,361 |
| `examples/books/page.vow` | 177,021 | 171,701 |
| `examples/chat.vow` | 77,539 | 78,573 |
| `examples/ui/gallery.vow` | 399,651 | 399,635 |
| `examples/ui/settings.vow` | 241,057 | 241,042 |
| `examples/ui/mail.vow` | 210,411 | 210,395 |
| `examples/ui/board.vow` | 192,391 | 192,375 |

## The controls of `std/ui/`

`web/rows_kit.vow` is the same table drawn with `std/ui/draw.vow`, where a row that did not change is skipped, and
`web/boxes.js` is a page written by hand that makes the same elements as it. The rows of both are `div`s and not
those of a `<table>`, so they are not to be compared with the tables above. `vow` is `web/rows.vow` from above.

```sh
vow build bench/web/rows.vow --target web -o target/bench/web/site --base /site/
vow build bench/web/rows_kit.vow --target web -o target/bench/web/kit --base /kit/
node bench/web/run.mjs target/bench/web --only vow,kit,boxes --rounds 12 --cpu
```

12 rounds (6 for 10,000 rows) on the same machine with a load of about 50. With `--cpu` the time counts in which the main thread was running, and not
the time that went by. Lower quartile, median in parentheses. React and Preact were not on the machine and were not measured again.

Script, layout and painting, ms:

| | vow | kit | by hand | kit / by hand |
|---|--:|--:|--:|--:|
| create 1,000 rows | 67.5 (72.3) | 50.6 (52.5) | 49.5 (51.9) | 1.02 |
| replace 1,000 rows | 76.3 (86.5) | 56.7 (62.2) | 59.3 (60.1) | 0.96 |
| update every 10th of 1,000 | 34.7 (36.6) | 10.7 (10.9) | 9.6 (10.4) | 1.11 |
| select a row of 1,000 | 2.1 (2.3) | 3.3 (3.6) | 2.5 (2.7) | 1.32 |
| swap two of 1,000 | 17.9 (21.2) | 8.7 (9.0) | 6.9 (8.2) | 1.26 |
| remove one of 1,000 | 24.2 (26.2) | 13.0 (14.1) | 11.9 (13.9) | 1.09 |
| append 1,000 to 1,000 | 92.2 (102.9) | 58.9 (69.7) | 55.7 (57.8) | 1.06 |
| clear 1,000 rows | 9.4 (9.9) | 6.1 (6.4) | 5.9 (6.9) | 1.03 |
| create 10,000 rows | 777.6 (833.8) | 539.8 (565.6) | 511.7 (557.2) | 1.05 |

Script, ms:

| | vow | kit | by hand |
|---|--:|--:|--:|
| create 1,000 rows | 6.5 (7.0) | 7.1 (7.7) | 5.4 (5.8) |
| replace 1,000 rows | 16.6 (17.5) | 11.1 (12.8) | 10.1 (10.9) |
| update every 10th of 1,000 | 2.7 (2.9) | 1.8 (2.0) | 0.8 (0.9) |
| select a row of 1,000 | 2.1 (2.3) | 1.3 (1.4) | 0.5 (0.6) |
| swap two of 1,000 | 2.7 (2.9) | 1.6 (1.6) | 0.6 (0.7) |
| remove one of 1,000 | 2.4 (3.0) | 1.3 (1.4) | 0.5 (0.6) |
| append 1,000 to 1,000 | 8.5 (9.2) | 7.7 (8.2) | 5.1 (5.5) |
| clear 1,000 rows | 8.8 (9.2) | 5.4 (5.7) | 5.2 (6.2) |
| create 10,000 rows | 85.7 (103.8) | 56.1 (65.3) | 56.8 (61.2) |

| | vow | kit | by hand |
|---|--:|--:|--:|
| memory when ready, KiB | 601 | 678 | 461 |
| memory with 1,000 rows, KiB | 831 | 938 | 729 |
| size, KiB | 101 | 199 | 6 |
| size, gzip, KiB | 33 | 67 | 3 |

A small change costs 0.8 to 1.0 ms more script than by hand: the stamps of 1,000 rows are compared. Choosing a row and swapping two are
more than 1.2 times the page by hand. The page is twice as large as one with `std/ui.vow`, since the program has the themes, layers and keys of all controls.
