<!-- Made by bench/compare/run.py --page. Change that, not this file. -->

# Vow and other languages

Vow next to Blood, Rust, C and Python, and in the features also Rattle: speed, size, compilers, mistakes and features. All of it is made by one command, [`bench/compare/run.py`](../bench/compare/README.md), which also checks that the programs of a row print the same. This page is written from its numbers.

**The times and cycles are provisional.** They were measured on 2026-12-25 while other work kept the machine busy. Instructions, sizes, mistakes and features do not depend on that.

## Where Vow is behind

### Speed, memory and size

In 23 of 66 comparisons Vow is ahead of all others, by 5 % or more. It is behind the best of them by 10 % or more in these 36:

| What | Vow takes, times the best | in instructions | The best | Why, where it is known |
|---|---:|---:|---|---|
| Compiler: build, nothing changed | 28.9 |  | Blood | every declaration is read, elaborated and hashed again before its proof is found in the cache, and `build` writes the program again |
| Compiler: check, nothing changed | 18.7 |  | Blood | every declaration is read, elaborated and hashed again before its proof is found in the cache, and `build` writes the program again |
| Library: expression `[0-9A-Za-z_]+` | 14.2 | 21.5 | Blood | each text is read twice, first from its end |
| Library: SHA-256 of 512 MiB | 7.93 | 27.1 | Rust | it does not use the SHA instructions of the processor |
| Compiler: check, one number changed | 6.51 |  | Blood | as when nothing changed |
| Library: gzip, 6 MB of text packed three times | 6.35 | 3.38 | Blood |  |
| Library: Base64 of 1 MiB, there and back, 200 times | 5.55 | 10.2 | Blood | `std/encoding.vow` uses no vector instructions |
| Library: gzip, unpacked ten times | 4.90 | 3.43 | Blood |  |
| Library: expression `timeout\|cache\|request [a-z]+` | 4.37 | 4.76 | Blood | each text is read twice, first from its end |
| Library: expression `([0-9]{4})-([0-9]{2})-([0-9]{2})` | 4.29 | 3.55 | Blood | each text is read twice, first from its end |
| Size: `sieve` as WebAssembly, packed | 3.62 |  | C |  |
| Tools: vjq `list: map(select(.public)) \| length` | 3.54 | 5.56 | bjq (Blood) |  |
| Library: expression `[a-z]+ing\b` | 3.41 | 2.58 | Blood | each text is read twice, first from its end |
| Library: expression `[a-z0-9.]+@[a-z0-9]+\.(com\|org)` | 3.26 | 2.87 | Blood | each text is read twice, first from its end |
| Tools: vjq `lines: -c .` | 2.64 | 3.15 | bjq (Blood) |  |
| Tools: vjq `lines: -c select(.score > 50) \| {id, title}` | 2.31 | 2.78 | bjq (Blood) |  |
| Compiler: build, one number changed | 1.91 |  | C | as when nothing changed |
| Tools: vjq `lines: -r .actor.login` | 1.88 | 2.92 | bjq (Blood) |  |
| Programs: `sorting` | 1.81 | 0.73 | Blood |  |
| Library: a number of 9,500 digits read | 1.68 | 2.97 | Blood |  |
| Memory: `sorting`, peak of memory | 1.68 |  | Blood |  |
| Library: numbers of 300,000 bits multiplied | 1.66 | 2.04 | Rust |  |
| Library: 5,000,000 numbers sorted, three times | 1.62 | 1.27 | Rust | `sort.vec` compares and exchanges; Blood has a sort of its own for numbers |
| Library: 6,000 bits divided by 3,000 | 1.58 | 1.36 | Blood |  |
| Library: a number of 9,500 digits printed | 1.57 | 1.79 | Rust |  |
| Library: a map in order: get, next, range, remove | 1.55 | 1.46 | Rust |  |
| Library: power modulo a number of 2,000 bits | 1.47 | 1.58 | Rust |  |
| Programs: `maps` | 1.39 | 1.27 | C, this processor | keys and values lie apart from the index, so a lookup reads memory twice |
| Programs: `editdist` | 1.36 | 0.97 | Rust |  |
| Library: a priority queue | 1.32 | 1.63 | Rust |  |
| Programs: `matmul` | 1.30 | 1.23 | C, this processor |  |
| Library: a queue with two ends | 1.28 | 1.64 | Rust | two vectors back to back, not a ring |
| Library: numbers of 3,000 bits multiplied | 1.25 | 1.44 | Rust |  |
| Compiler: check, from nothing | 1.24 |  | Rust |  |
| Tools: vgrep `0x[0-9a-f]{8}\b` | 1.17 | 1.42 | bgrep (Blood) |  |
| Programs: `wordcount` | 1.13 | 1.10 | Blood |  |

### Mistakes that Vow does not notice

| Mistake | In Vow | Elsewhere |
|---|---|---|
| a piece whose end lies before its start | silently wrong | Blood: stopped at run time; Rust: stopped at run time; C: stopped at run time; C, sanitizers: stopped at run time |
| integer overflow that gives a wrong number | silently wrong | Blood: stopped at run time; Python: cannot be written; C, sanitizers: reported, continued |
| recursion without end | not noticed | Blood: stopped at run time; Python: stopped at run time; C, sanitizers: stopped at run time |
| text cut in the middle of a character | silently wrong | Blood: stopped at run time; Rust: stopped at run time; Python: cannot be written |
| an error of writing ignored | silently wrong | Blood: compile error; Python: stopped at run time |
| a loop without end | not noticed | no other language notices it |
| two threads wait for each other | not noticed | no other language notices it |

### Features that Vow does not have

What whole kinds of programs need comes first, then what most of the others have. The first is our judgement.

| Feature | Vow has | Others that have it |
|---|---|---|
| A function returns a view into what it borrowed | it copies, or the caller indexes | Blood, Rust, C, Python, Rattle |
| Calling C, and being called from C | only the browser's side of a page | Blood, Rust, C, Python, Rattle |
| Integers of 8 to 64 bits, with and without sign | `i64`; arrays store narrow numbers | Blood, Rust, C, Rattle, Python (part) |
| An overflow of a number is noticed | wraps around, unless the program states a bound | Blood, Python, Rattle, Rust (part), C (part) |
| Traits or interfaces | operations are passed as arguments | Blood, Rust, Python, Rattle |
| Starting other programs | nothing | Blood, Rust, C, Python |
| Windows | through WebAssembly | Rust, C, Python, Blood (part) |
| SQL databases | nothing | Blood, Python, Rust (package), C (package) |
| Native windows | nothing | Blood, Python, Rust (package), C (package) |
| HTTP/2 and WebSockets | nothing | Blood, Rust (package), C (package), Python (package) |
| A place where packages are published and found | packages come from Git or a directory | Rust, Python, C (package) |
| Variables that change | `let n = n + 1;` and the arguments of a loop | Blood, Rust, C, Python, Rattle |
| The AES and SHA instructions of the processor | SHA-256 is computed with ordinary instructions | Blood, C, Python, Rattle, Rust (package) |
| Something runs by itself at the end of a block | freed by hand; the compiler finds what is forgotten | Blood, Rust, Python, Rattle |
| Programmers write their own `derive` or macro | only the built-in ones | Blood, Rust, Python, C (part), Rattle (part) |
| zstd, zip and tar | gzip | Blood, Python, Rust (package), C (package), Rattle (part) |
| Profiler | `perf` shows addresses without names | Blood, Python, Rust (package), C (package), Rattle (part) |
| Unicode: case, characters of several code points, normal forms | a text is bytes | Blood, Python, Rust (part), C (package), Rattle (part) |
| A failure that is ignored is an error | a result without memory in it can be dropped unseen | Blood, Python, Rattle, Rust (part) |
| Code that runs while compiling | constant tables | Blood, Rust, Rattle, C (part) |
| Debugger with lines and variables | nothing | Rust, C, Python, Blood (part) |
| Programs that fill the terminal | nothing | Blood, Python, Rust (package), C (package) |
| Pictures (PNG, JPEG) | nothing | Blood, Rust (package), C (package), Python (package) |
| YAML, XML, Protobuf, MessagePack, CBOR | nothing | Blood, Rust (package), C (package), Python (part) |
| The generated machine code is proved | tested, not proved | Rattle, C (package) |
| Numbers with a point of 32 bits | in arrays and vectors only | Blood, Rust, C, Rattle, Python (part) |
| macOS | ARM64 only | Blood, Rust, C, Python |
| Phones | as a page | Blood, Rust, C, Python |
| Linter | nothing | Blood, Rust, C, Python (package) |
| Command for benchmarks | nothing | Blood, Python, Rust (package), C (package) |
| Changing a program while it runs | nothing | Blood, Python, Rust (package), C (package) |
| Time zones by name | nothing | Blood, Python, Rust (package), C (part) |
| gRPC and HTTP/3 | nothing | Blood, Rust (package), C (package), Python (package) |
| One value of several types behind an interface (`dyn`) | a record of stored functions | Rust, Python, Rattle |
| Files and sockets in WebAssembly outside of a browser (WASI) | files in Node, Bun and Deno; no sockets | Rust, C, Blood (part), Python (part) |
| Sound | nothing | Blood, Rust (package), C (package), Python (part) |
| Without an operating system | nothing | Rust, C, Python (package) |
| Coverage of tests | nothing | Rust, C, Python (package) |
| Computing on the graphics card | nothing | Blood (part), Rust (package), C (package), Python (package) |
| Programs that cannot deadlock | `vow test --schedules` looks for deadlocks | Rattle (part) |

## Programs

The 17 programs of [bench/apps](../bench/README.md), each written by hand in every language, with the same output. Vow and Blood are built as their compilers do it
by themselves (Blood for processors with AVX2, Vow for all, with a look at the start whether there is AVX2), C with `clang -O3`, Rust with `-C opt-level=3`.

Processor cycles. The first column of numbers is Vow's in thousands of millions, the others are how many times as many the same program takes:

| Program | Vow, 10⁹ cycles | Blood | C | C, this processor | Rust | Python |
|---|---:|---:|---:|---:|---:|---:|
| `sieve` | 0.22 | 1.18 | 1.23 | 1.19 | 1.08 | 14.5 |
| `matmul` | 0.44 | 1.87 | 1.71 | 0.77 | 1.81 | 34.8 |
| `json` | 0.55 | 1.12 | 0.98 | 1.08 | 1.06 | 9.09 |
| `wordcount` | 0.25 | 0.89 | 0.96 | 1.00 | 1.22 | 40.5 |
| `vm` | 0.44 | 1.67 | 1.18 | 1.20 | 1.15 | 56.6 |
| `trees` | 0.45 | 4.11 | 2.92 | 2.33 | 2.55 | 57.9 |
| `queens` | 1.25 | 1.00 | 1.00 | 1.01 | 1.09 | 12.4 |
| `life` | 0.04 | 17.6 | 15.9 | 18.4 | 20.8 | 112.0 |
| `editdist` | 0.71 | 1.04 | 0.74 | 1.00 | 0.73 | 3.67 |
| `path` | 0.57 | 1.64 | 1.45 | 1.36 | 1.20 | 55.5 |
| `nbody` | 0.77 | 1.22 | 1.29 | 1.11 | 1.25 | 9.34 |
| `mandelbrot` | 0.62 | 1.03 | 1.02 | 0.96 | 1.01 | 10.4 |
| `wc` | 0.50 | 1.63 | 1.52 | 1.57 | 1.52 | 4.19 |
| `maps` | 1.48 | 1.23 | 0.75 | 0.72 | 1.67 | 9.94 |
| `sorting` | 0.36 | 0.55 | 2.01 | 2.20 | 0.93 | 15.7 |
| `blur` | 0.08 | 1.94 | 3.65 | 1.99 | 1.29 | 11.5 |
| `saxpy` | 0.15 | 0.97 | 1.89 | 0.98 | 2.05 | 2.76 |

Instructions, which do not depend on what else the machine did:

| Program | Vow, 10⁹ instructions | Blood | C | C, this processor | Rust | Python |
|---|---:|---:|---:|---:|---:|---:|
| `sieve` | 0.41 | 0.74 | 1.02 | 1.11 | 0.95 | 27.2 |
| `matmul` | 1.74 | 2.23 | 2.16 | 0.81 | 2.16 | 28.4 |
| `json` | 1.73 | 1.19 | 1.11 | 1.10 | 1.15 | 10.1 |
| `wordcount` | 0.53 | 0.91 | 0.89 | 0.86 | 0.96 | 54.2 |
| `vm` | 1.45 | 1.13 | 0.88 | 0.87 | 1.20 | 65.5 |
| `trees` | 0.93 | 6.71 | 3.62 | 3.62 | 4.06 | 50.6 |
| `queens` | 0.81 | 1.07 | 0.97 | 0.97 | 1.20 | 70.8 |
| `life` | 0.13 | 11.9 | 9.93 | 9.91 | 13.0 | 139.9 |
| `editdist` | 1.70 | 1.09 | 1.03 | 0.82 | 1.03 | 5.38 |
| `path` | 0.93 | 1.26 | 0.85 | 0.86 | 1.17 | 71.4 |
| `nbody` | 1.98 | 0.86 | 1.34 | 0.88 | 1.17 | 13.0 |
| `mandelbrot` | 1.28 | 0.61 | 0.87 | 0.73 | 0.87 | 16.4 |
| `wc` | 2.20 | 0.49 | 0.60 | 0.71 | 0.58 | 2.08 |
| `maps` | 0.56 | 1.27 | 0.78 | 0.79 | 1.87 | 30.3 |
| `sorting` | 0.39 | 1.36 | 1.08 | 1.08 | 0.95 | 19.8 |
| `blur` | 0.29 | 2.21 | 5.01 | 2.25 | 1.83 | 13.8 |
| `saxpy` | 0.61 | 0.58 | 1.89 | 0.62 | 1.88 | 2.14 |

Peak of memory:

| Program | Vow, MB | Blood | C | C, this processor | Rust | Python |
|---|---:|---:|---:|---:|---:|---:|
| `sieve` | 19.5 | 1.09 | 1.07 | 1.07 | 1.10 | 2.54 |
| `matmul` | 3.7 | 1.45 | 1.35 | 1.35 | 1.52 | 8.54 |
| `json` | 3.3 | 1.50 | 1.42 | 1.38 | 1.58 | 5.27 |
| `wordcount` | 14.3 | 0.98 | 0.95 | 0.95 | 0.98 | 2.21 |
| `vm` | 0.3 | 6.50 | 5.50 | 5.50 | 7.00 | 40.5 |
| `trees` | 8.2 | 1.22 | 1.17 | 1.17 | 1.22 | 2.77 |
| `queens` | 0.3 | 5.00 | 5.50 | 5.50 | 7.00 | 39.5 |
| `life` | 0.5 | 4.25 | 3.50 | 3.50 | 4.75 | 21.5 |
| `editdist` | 0.3 | 7.50 | 6.50 | 6.50 | 8.00 | 42.0 |
| `path` | 19.6 | 1.10 | 1.08 | 1.08 | 1.10 | 5.11 |
| `nbody` | 0.3 | 5.00 | 6.00 | 6.00 | 8.00 | 41.5 |
| `mandelbrot` | 0.3 | 5.00 | 5.50 | 5.50 | 7.50 | 40.5 |
| `wc` | 0.3 | 7.00 | 6.00 | 6.00 | 7.50 | 42.5 |
| `maps` | 12.1 | 0.99 | 1.19 | 1.19 | 1.24 | 3.10 |
| `sorting` | 18.4 | 0.60 | 1.07 | 1.07 | 1.12 | 4.75 |
| `blur` | 0.5 | 4.50 | 3.75 | 3.75 | 4.75 | 37.1 |
| `saxpy` | 0.3 | 7.00 | 5.50 | 6.00 | 7.50 | 42.5 |

Processor time to compile, and the size of the program without symbols:

| Program | Vow | Blood | C | Rust |
|---|---:|---:|---:|---:|
| `sieve` | 0.04 s, 8.2 KB | 1.91 s, 134 KB | 0.13 s, 14.5 KB | 0.34 s, 338 KB |
| `matmul` | 0.04 s, 10.3 KB | 2.44 s, 139 KB | 0.15 s, 14.6 KB | 0.33 s, 339 KB |
| `json` | 0.18 s, 44.6 KB | 2.01 s, 158 KB | 0.36 s, 18.7 KB | 0.40 s, 350 KB |
| `wordcount` | 0.06 s, 17.2 KB | 1.74 s, 146 KB | 0.16 s, 14.6 KB | 0.32 s, 341 KB |
| `vm` | 0.04 s, 10.8 KB | 1.58 s, 137 KB | 0.12 s, 14.5 KB | 0.19 s, 339 KB |
| `trees` | 0.05 s, 15.4 KB | 1.72 s, 135 KB | 0.24 s, 14.5 KB | 0.24 s, 339 KB |
| `queens` | 0.04 s, 10.5 KB | 1.69 s, 126 KB | 0.13 s, 14.5 KB | 0.19 s, 339 KB |
| `life` | 0.05 s, 10.4 KB | 1.67 s, 140 KB | 0.17 s, 14.5 KB | 0.26 s, 339 KB |
| `editdist` | 0.04 s, 11.3 KB | 1.64 s, 143 KB | 0.15 s, 14.5 KB | 0.26 s, 340 KB |
| `path` | 0.06 s, 10.1 KB | 1.60 s, 142 KB | 0.16 s, 14.5 KB | 0.30 s, 341 KB |
| `nbody` | 0.12 s, 26.0 KB | 1.70 s, 142 KB | 0.15 s, 14.8 KB | 0.20 s, 364 KB |
| `mandelbrot` | 0.02 s, 1.4 KB | 1.51 s, 126 KB | 0.12 s, 14.5 KB | 0.22 s, 338 KB |
| `wc` | 0.25 s, 17.8 KB | 1.85 s, 156 KB | 0.12 s, 14.6 KB | 0.25 s, 347 KB |
| `maps` | 0.18 s, 22.7 KB | 1.76 s, 150 KB | 0.17 s, 14.5 KB | 0.38 s, 353 KB |
| `sorting` | 0.64 s, 26.2 KB | 2.04 s, 146 KB | 0.14 s, 14.6 KB | 0.38 s, 345 KB |
| `blur` | 0.05 s, 10.2 KB | 1.71 s, 140 KB | 0.18 s, 14.5 KB | 0.29 s, 340 KB |
| `saxpy` | 0.04 s, 8.9 KB | 1.66 s, 138 KB | 0.15 s, 14.5 KB | 0.23 s, 339 KB |

## The library

The same work with what comes with each language. Rust has little of it in its own library, so it uses what most programs take:
`sha2` 0.10.9, `serde_json` 1.0.157, `base64` 0.22.1, `flate2` 1.1.11, `crc32fast` 1.5.6, `regex` 1.13.2, `num-bigint` 0.4.8, `num-integer` 0.1.47.

Cycles, as above:

| Work | Vow, 10⁹ cycles | Blood | Rust | C | Python |
|---|---:|---:|---:|---:|---:|
| SHA-256 of 512 MiB | 9.15 | 0.13 | 0.13 |  | 0.14 |
| JSON read into values, five times 20 MB | 2.65 | 0.97 | 1.04 |  | 1.58 |
| 5,000,000 numbers sorted, three times | 1.70 | 0.64 | 0.62 | 4.61 |  |
| Base64 of 1 MiB, there and back, 200 times | 1.65 | 0.18 | 0.56 |  |  |
| gzip, 6 MB of text packed three times | 4.07 | 0.16 | 1.29 |  |  |
| gzip, unpacked ten times | 1.75 | 0.20 | 1.35 |  |  |
| expression `([0-9]{4})-([0-9]{2})-([0-9]{2})` | 0.47 | 0.23 | 0.34 |  |  |
| expression `[0-9A-Za-z_]+` | 1.36 | 0.07 | 0.88 |  |  |
| expression `[a-z0-9.]+@[a-z0-9]+\.(com\|org)` | 0.14 | 0.31 | 0.51 |  |  |
| expression `(?m)^.*ERROR.*$` | 0.06 | 1.97 | 3.41 |  |  |
| expression `[a-z]+ing\b` | 0.53 | 0.29 | 0.63 |  |  |
| expression `timeout\|cache\|request [a-z]+` | 0.58 | 0.23 | 0.59 |  |  |
| numbers of 3,000 bits multiplied | 0.18 | 1.07 | 0.80 |  |  |
| numbers of 300,000 bits multiplied | 0.22 | 4.17 | 0.60 |  |  |
| 6,000 bits divided by 3,000 | 0.36 | 0.63 | 0.79 |  |  |
| a number of 9,500 digits printed | 0.12 | 1.97 | 0.64 |  |  |
| a number of 9,500 digits read | 0.06 | 0.59 | 0.65 |  |  |
| power modulo a number of 2,000 bits | 0.26 | 1.18 | 0.68 |  |  |
| greatest common divisor of 3,700 bits | 0.19 | 3.41 | 1.99 |  |  |
| a queue with two ends | 1.37 | 0.99 | 0.78 |  |  |
| a priority queue | 9.19 | 0.78 | 0.76 |  |  |
| a map in order: get, next, range, remove | 12.40 | 0.67 | 0.64 |  |  |

## Tools

A search through the headers of Linux (`linux-headers-6.8.0-155`) and a filter for 30 MB of JSON, against the tools that everybody uses and those that Blood has. All print the same. Cycles of all threads together, as above, without what the system does to open and read the files:

| Arguments | vgrep (Vow), 10⁹ cycles | bgrep (Blood) | ripgrep (Rust) |
|---|---:|---:|---:|
| `kmalloc` | 0.14 | 1.13 | 1.55 |
| `zzzzqqqq` | 0.13 | 1.22 | 1.59 |
| `-c return` | 0.19 | 1.21 | 1.46 |
| `(?i)spinlock` | 0.14 | 1.22 | 1.89 |
| `[a-z]+_lock\(` | 0.12 | 1.38 | 1.84 |
| `EXPORT_SYMBOL\|MODULE_LICENSE\|late_initcall` | 0.14 | 1.21 | 1.68 |
| `0x[0-9a-f]{8}\b` | 0.27 | 0.86 | 1.25 |

| Arguments | vjq (Vow), 10⁹ cycles | bjq (Blood) | jq (C) |
|---|---:|---:|---:|
| `lines: -c .` | 0.44 | 0.38 | 7.07 |
| `lines: -r .actor.login` | 0.20 | 0.53 | 7.29 |
| `lines: -c select(.score > 50) \| {id, title}` | 0.31 | 0.43 | 5.22 |
| `list: map(select(.public)) \| length` | 0.30 | 0.28 | 8.59 |
| `list: -c group_by(.type) \| map({type: .[0].type, stars: map(.stats.stars) \| add})` | 0.62 | 3.08 | 5.85 |

## Compilers

One program of 50 files with 2,000 functions, written by a script in each language (Vow 16,755, Blood 15,257, Rust 18,355, C 18,771 lines). Seconds, and in brackets the time of all processors together. A check of Vow includes the proofs and the second checker; a check of C is `-fsyntax-only`. Vow has no build without optimisation that is meant to be faster.

| What | Vow | Blood | Rust | C |
|---|---:|---:|---:|---:|
| check, from nothing | 1.70 (1.18) | 2.84 (1.93) | 1.37 (1.10) | 2.71 (3.55) |
| check, nothing changed | 0.66 (0.54) | 0.04 (0.02) | 1.00 (0.33) | 0.27 (0.20) |
| check, one number changed | 0.73 (0.59) | 0.11 (0.05) | 0.95 (0.34) | 0.26 (0.27) |
| build, from nothing | 3.46 (2.43) | 27.43 (38.87) | 13.03 (24.31) | 15.43 (18.73) |
| build, nothing changed | 1.82 (1.56) | 0.06 (0.03) | 1.18 (0.52) | 0.43 (0.31) |
| build, one number changed | 1.61 (1.55) | 4.11 (2.37) | 1.18 (0.99) | 0.84 (0.65) |
| build, not optimised, from nothing |  | 10.36 (5.79) | 4.32 (2.94) | 3.80 (4.56) |
| build, not optimised, nothing changed |  | 0.05 (0.02) | 1.26 (0.56) | 0.32 (0.29) |
| build, not optimised, one number changed |  | 1.28 (0.68) | 0.98 (0.67) | 0.31 (0.36) |

## Size

Bytes, without symbols:

| What | Vow | Blood | Rust | C |
|---|---:|---:|---:|---:|
| Hello, world | 7,296 | 102,496 | 337,208 | 14,520 |
| `sieve` as WebAssembly | 3,654 | 5,528 | 15,262 | 704 |
| the same with gzip | 1,750 | 2,715 | 6,400 | 484 |

The compiler with its library: Vow 18.3 MB, needs nothing else; Rust 678 MB, needs a C linker; Blood 257 MB, needs Clang 16 or later.

## Mistakes

25 small programs, each with one mistake, in the way it is usually made in that language. What happens is observed by a script: the compiler refuses it, the program stops, or nobody notices. *Cannot be written* counts as refused. 16 of them have a corrected twin in Vow, which is accepted. Rust and C are built with optimisation; without it Rust stops at an overflow. The programs: [bench/safety](../bench/safety/README.md) and [bench/compare/safety](../bench/compare/README.md).

| Mistake | Vow | Blood | Rust | Python | C | C, sanitizers |
|---|---|---|---|---|---|---|
| read past the end of an array | compile error | stopped at run time | stopped at run time | stopped at run time | silently wrong | stopped at run time |
| write past the end of an array | compile error | stopped at run time | stopped at run time | stopped at run time | silently wrong | reported, continued |
| use after free or move | compile error | compile error | compile error | cannot be written | silently wrong | stopped at run time |
| memory freed twice | compile error | compile error | compile error | cannot be written | stopped at run time | stopped at run time |
| memory never freed | compile error | compile error | not noticed | not noticed | not noticed | stopped at run time |
| a missing value used | compile error | compile error | stopped at run time | stopped at run time | silently wrong | stopped at run time |
| division by zero | compile error | stopped at run time | stopped at run time | stopped at run time | stopped at run time | stopped at run time |
| integer overflow that gives a wrong index | compile error | stopped at run time | stopped at run time | cannot be written | silently wrong | stopped at run time |
| integer overflow that gives a wrong number | silently wrong | stopped at run time | silently wrong | cannot be written | silently wrong | reported, continued |
| a forgotten case | compile error | compile error | compile error | silently wrong | silently wrong, a warning | silently wrong, a warning |
| recursion without end | not noticed | stopped at run time | silently wrong | stopped at run time | silently wrong | stopped at run time |
| a loop without end | not noticed | not noticed | not noticed | not noticed | silently wrong | not noticed |
| two threads change the same number | compile error | compile error | compile error | silently wrong | silently wrong | silently wrong |
| a function that breaks its specification | compile error | stopped at run time | stopped at run time | stopped at run time | stopped at run time | stopped at run time |
| a variable used before it has a value | cannot be written | cannot be written | compile error | stopped at run time | silently wrong | silently wrong |
| a view returned of what the function frees | cannot be written | compile error | compile error | cannot be written | silently wrong | stopped at run time |
| a list changed while it is read | compile error | compile error | compile error | silently wrong | silently wrong | stopped at run time |
| a number too big for a byte | compile error | silently wrong | silently wrong | stopped at run time | silently wrong | silently wrong |
| an error of writing ignored | silently wrong | compile error | silently wrong, a warning | stopped at run time | silently wrong | silently wrong |
| recursion 3,000,000 deep, over a list | stopped at run time | stopped at run time | stopped at run time | stopped at run time | stopped at run time | stopped at run time |
| two threads wait for each other | not noticed | not noticed | not noticed | not noticed | not noticed | not noticed |
| a file used after it was closed | compile error | compile error | compile error | stopped at run time | silently wrong | silently wrong |
| a file never closed | compile error | compile error | cannot be written | cannot be written | not noticed | not noticed |
| text cut in the middle of a character | silently wrong | stopped at run time | stopped at run time | cannot be written | silently wrong | silently wrong |
| a piece whose end lies before its start | silently wrong | stopped at run time | stopped at run time | silently wrong | stopped at run time | stopped at run time |
| **refused before it runs** | 17 | 12 | 9 | 7 | 0 | 0 |
| **noticed at the latest while it runs** | 18 | 22 | 18 | 18 | 5 | 15 |

## Features

*yes*: with the language. *package*: not with it, but in a package that many use. *part*: with the limit that is named. Each answer links its source. For Vow a script tries it. For Blood it is the repository at [v0.0.23](https://github.com/anomalyco/blood/tree/v0.0.23) of 2026-12-25, for Rattle at [3237c1496b](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56) of 2026-12-17: a script finds the sentence that the answer rests on in the file that is linked. Rattle was not run, because building its compiler takes hours and more memory than was at hand.

### Mistakes and proofs

| Feature | Vow | Blood | Rust | C | Python | Rattle |
|---|---|---|---|---|---|---|
| An index is proved to be in bounds | [yes](PROOFS.md) | [no](https://github.com/anomalyco/blood/blob/v0.0.23/docs/guide/traps.md): stops at run time | [no](https://doc.rust-lang.org/reference/expressions/array-expr.html): stops at run time | [no](https://clang.llvm.org/docs/AddressSanitizer.html): only with a sanitizer | [no](https://docs.python.org/3/library/exceptions.html#IndexError): an exception | [yes](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/README.md) |
| What a function demands and promises is proved | [yes](PROOFS.md) | [no](https://github.com/anomalyco/blood/blob/v0.0.23/.github/SECURITY.md): `requires` and `ensures` are checked while the program runs | [no](https://doc.rust-lang.org/std/macro.debug_assert.html): assertions | [no](https://en.cppreference.com/w/c/error/assert): assertions | [no](https://docs.python.org/3/reference/simple_stmts.html#the-assert-statement): assertions | [yes](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/README.md) |
| An overflow of a number is noticed | [no](ROADMAP.md): wraps around, unless the program states a bound | [yes](https://github.com/anomalyco/blood/blob/v0.0.23/docs/guide/traps.md): stops at run time | [part](https://doc.rust-lang.org/reference/expressions/operator-expr.html#overflow): stops in builds for development | [part](https://clang.llvm.org/docs/UndefinedBehaviorSanitizer.html): with a sanitizer | [yes](https://docs.python.org/3/library/stdtypes.html#numeric-types-int-float-complex): integers have no limit | [yes](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/GUIDE.md): proved not to happen |
| A pure function is proved to end | [yes](LANGUAGE.md) | [part](https://github.com/anomalyco/blood/blob/v0.0.23/docs/guide/traps.md): for functions in contracts | [no](https://doc.rust-lang.org/reference/items/functions.html) | [no](https://en.cppreference.com/w/c/language/functions) | [no](https://docs.python.org/3/library/exceptions.html#RecursionError) | [yes](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/README.md) |
| Memory safety without a garbage collector | [yes](LANGUAGE.md) | [part](https://github.com/anomalyco/blood/blob/v0.0.23/.github/SECURITY.md): the ownership checker has known gaps | [yes](https://doc.rust-lang.org/book/ch04-00-understanding-ownership.html) | [no](https://en.cppreference.com/w/c/language/behavior) | [no](https://docs.python.org/3/c-api/refcounting.html): counts references | [yes](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/README.md) |
| What is forgotten to be freed or closed is an error | [yes](LANGUAGE.md) | [yes](https://github.com/anomalyco/blood/blob/v0.0.23/docs/guide/ownership.md): for types that are declared `linear`; others are freed by themselves | [no](https://doc.rust-lang.org/book/ch15-06-reference-cycles.html): freed by itself; cycles leak | [no](https://clang.llvm.org/docs/LeakSanitizer.html): with a sanitizer | [no](https://docs.python.org/3/library/gc.html): freed by itself | [yes](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/GUIDE.md) |
| A failure that is ignored is an error | [no](IO.md): a result without memory in it can be dropped unseen | [yes](https://github.com/anomalyco/blood/blob/v0.0.23/docs/guide/effects.md) | [part](https://doc.rust-lang.org/std/result/index.html#results-must-be-used): a warning | [no](https://en.cppreference.com/w/c/io/fwrite) | [yes](https://docs.python.org/3/tutorial/errors.html): an exception | [yes](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/GUIDE.md) |
| The signature says what a function reaches (files, network, clock) | [yes](LANGUAGE.md#44-what-a-program-reaches) | [yes](https://github.com/anomalyco/blood/blob/v0.0.23/docs/guide/effects.md) | [no](https://doc.rust-lang.org/reference/items/functions.html) | [no](https://en.cppreference.com/w/c/language/functions) | [no](https://docs.python.org/3/library/typing.html) | [part](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/README.md) |
| Programs that cannot deadlock | [no](ROADMAP.md): `vow test --schedules` looks for deadlocks | [no](https://github.com/anomalyco/blood/blob/v0.0.23/docs/guide/testing.md): a scheduler for tests | [no](https://doc.rust-lang.org/book/ch16-03-shared-state.html) | [no](https://en.cppreference.com/w/c/thread/mtx_lock) | [no](https://docs.python.org/3/library/threading.html) | [part](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/GUIDE.md): for programs that do no input or output |
| The generated machine code is proved | [no](TRUST.md): tested, not proved | [no](https://github.com/anomalyco/blood/blob/v0.0.23/docs/guide/ffi.md): LLVM through Clang | [no](https://rustc-dev-guide.rust-lang.org/backend/codegen.html): LLVM | [package](https://compcert.org/): CompCert | [no](https://devguide.python.org/) | [yes](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/README.md) |

### The language

| Feature | Vow | Blood | Rust | C | Python | Rattle |
|---|---|---|---|---|---|---|
| Integers of 8 to 64 bits, with and without sign | [no](ROADMAP.md): `i64`; arrays store narrow numbers | [yes](https://github.com/anomalyco/blood/blob/v0.0.23/docs/guide/language.md) | [yes](https://doc.rust-lang.org/reference/types/numeric.html) | [yes](https://en.cppreference.com/w/c/types/integer) | [part](https://docs.python.org/3/library/array.html): one type without a limit; narrow in arrays | [yes](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/REFERENCE.md) |
| Numbers with a point of 32 bits | [no](FLOATS.md): in arrays and vectors only | [yes](https://github.com/anomalyco/blood/blob/v0.0.23/docs/guide/language.md) | [yes](https://doc.rust-lang.org/reference/types/numeric.html) | [yes](https://en.cppreference.com/w/c/language/type) | [part](https://docs.python.org/3/library/array.html): in arrays | [yes](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/GUIDE.md) |
| Traits or interfaces | [no](ROADMAP.md): operations are passed as arguments | [yes](https://github.com/anomalyco/blood/blob/v0.0.23/docs/guide/language.md) | [yes](https://doc.rust-lang.org/book/ch10-02-traits.html) | [no](https://en.cppreference.com/w/c/language) | [yes](https://docs.python.org/3/library/abc.html) | [yes](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/GUIDE.md): with laws that are proved |
| One value of several types behind an interface (`dyn`) | [no](LANGUAGE.md#57-functions-that-are-stored): a record of stored functions | [no](https://github.com/anomalyco/blood/blob/v0.0.23/docs/guide/traps.md) | [yes](https://doc.rust-lang.org/reference/types/trait-object.html) | [no](https://en.cppreference.com/w/c/language): function pointers | [yes](https://docs.python.org/3/tutorial/classes.html) | [yes](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/GUIDE.md) |
| A function returns a view into what it borrowed | [no](ROADMAP.md): it copies, or the caller indexes | [yes](https://github.com/anomalyco/blood/blob/v0.0.23/docs/guide/ownership.md) | [yes](https://doc.rust-lang.org/book/ch10-03-lifetime-syntax.html) | [yes](https://en.cppreference.com/w/c/language/pointer): unchecked | [yes](https://docs.python.org/3/library/stdtypes.html#memoryview) | [yes](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/README.md) |
| Variables that change | [no](FROM.md): `let n = n + 1;` and the arguments of a loop | [yes](https://github.com/anomalyco/blood/blob/v0.0.23/docs/guide/ownership.md) | [yes](https://doc.rust-lang.org/book/ch03-01-variables-and-mutability.html) | [yes](https://en.cppreference.com/w/c/language/operator_assignment) | [yes](https://docs.python.org/3/reference/simple_stmts.html#assignment-statements) | [yes](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/GUIDE.md) |
| `for` over a range or a container | [yes](LANGUAGE.md#66-loops) | [yes](https://github.com/anomalyco/blood/blob/v0.0.23/docs/guide/language.md) | [yes](https://doc.rust-lang.org/reference/expressions/loop-expr.html#iterator-loops) | [part](https://en.cppreference.com/w/c/language/for): over numbers | [yes](https://docs.python.org/3/reference/compound_stmts.html#the-for-statement) | [yes](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/REFERENCE.md) |
| Something runs by itself at the end of a block | [no](FROM.md): freed by hand; the compiler finds what is forgotten | [yes](https://github.com/anomalyco/blood/blob/v0.0.23/docs/guide/effects.md) | [yes](https://doc.rust-lang.org/book/ch15-03-drop.html) | [no](https://en.cppreference.com/w/c/language/statements) | [yes](https://docs.python.org/3/reference/compound_stmts.html#the-with-statement) | [yes](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/GUIDE.md) |
| Code that runs while compiling | [part](LANGUAGE.md): constant tables | [yes](https://github.com/anomalyco/blood/blob/v0.0.23/docs/blood-defaults.md) | [yes](https://doc.rust-lang.org/reference/const_eval.html) | [part](https://en.cppreference.com/w/c/language/constant_expression): constants | [no](https://docs.python.org/3/reference/index.html) | [yes](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/REFERENCE.md) |
| Functions written from a type (`derive`) | [yes](LANGUAGE.md#58-functions-that-are-written-for-you) | [yes](https://github.com/anomalyco/blood/blob/v0.0.23/README.md) | [yes](https://doc.rust-lang.org/reference/attributes/derive.html) | [no](https://en.cppreference.com/w/c/language) | [yes](https://docs.python.org/3/library/dataclasses.html) | [yes](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/GUIDE.md) |
| Programmers write their own `derive` or macro | [no](ROADMAP.md): only the built-in ones | [yes](https://github.com/anomalyco/blood/blob/v0.0.23/README.md): packages have their own | [yes](https://doc.rust-lang.org/reference/procedural-macros.html) | [part](https://en.cppreference.com/w/c/preprocessor/replace): text macros | [yes](https://docs.python.org/3/reference/datamodel.html#metaclasses) | [part](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/GUIDE.md): macros by example |
| Tasks that can be cancelled or have a time limit | [yes](THREADS.md) | [yes](https://github.com/anomalyco/blood/blob/v0.0.23/docs/guide/concurrency.md) | [package](https://docs.rs/tokio/latest/tokio/time/fn.timeout.html): tokio | [no](https://en.cppreference.com/w/c/thread) | [yes](https://docs.python.org/3/library/asyncio-task.html#timeouts) | [yes](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/GUIDE.md) |
| Vector instructions by hand | [yes](VECTORS.md) | [yes](https://github.com/anomalyco/blood/blob/v0.0.23/docs/guide/perf.md) | [yes](https://doc.rust-lang.org/core/arch/index.html) | [yes](https://clang.llvm.org/docs/LanguageExtensions.html#vectors-and-extended-vectors) | [package](https://numpy.org/doc/stable/reference/simd/index.html): NumPy, behind its functions | [yes](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/GUIDE.md) |

### Where programs run

| Feature | Vow | Blood | Rust | C | Python | Rattle |
|---|---|---|---|---|---|---|
| Calling C, and being called from C | [no](FROM.md): only the browser's side of a page | [yes](https://github.com/anomalyco/blood/blob/v0.0.23/docs/guide/ffi.md) | [yes](https://doc.rust-lang.org/nomicon/ffi.html) | [yes](https://en.cppreference.com/w/c/language/extern) | [yes](https://docs.python.org/3/library/ctypes.html) | [yes](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/GUIDE.md): without a theorem for the program |
| Linux on x86-64 and ARM64 | [yes](LANGUAGE.md#95-targets-and-optimisation) | [yes](https://github.com/anomalyco/blood/blob/v0.0.23/docs/targets.md): x86-64 from 2013 on, unless `BLOOD_CPU=generic` | [yes](https://doc.rust-lang.org/rustc/platform-support.html) | [yes](https://clang.llvm.org/docs/CrossCompilation.html) | [yes](https://peps.python.org/pep-0011/) | [part](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/README.md) |
| macOS | [part](ROADMAP.md): ARM64 only | [yes](https://github.com/anomalyco/blood/blob/v0.0.23/docs/targets.md) | [yes](https://doc.rust-lang.org/rustc/platform-support.html) | [yes](https://clang.llvm.org/docs/CrossCompilation.html) | [yes](https://peps.python.org/pep-0011/) | [no](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/README.md) |
| Windows | [no](ROADMAP.md): through WebAssembly | [part](https://github.com/anomalyco/blood/blob/v0.0.23/docs/targets.md): experimental | [yes](https://doc.rust-lang.org/rustc/platform-support.html) | [yes](https://clang.llvm.org/docs/CrossCompilation.html) | [yes](https://docs.python.org/3/using/windows.html) | [no](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/README.md) |
| Phones | [no](WEB.md): as a page | [yes](https://github.com/anomalyco/blood/blob/v0.0.23/docs/targets.md) | [yes](https://doc.rust-lang.org/rustc/platform-support.html) | [yes](https://developer.android.com/ndk/guides) | [yes](https://docs.python.org/3/using/ios.html) | [no](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/README.md) |
| WebAssembly in a browser | [yes](WEB.md) | [yes](https://github.com/anomalyco/blood/blob/v0.0.23/docs/targets.md) | [yes](https://doc.rust-lang.org/rustc/platform-support/wasm32-unknown-unknown.html) | [yes](https://emscripten.org/): with Emscripten or `wasm-ld` | [package](https://pyodide.org/): Pyodide | [no](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/README.md) |
| Files and sockets in WebAssembly outside of a browser (WASI) | [no](ROADMAP.md): files in Node, Bun and Deno; no sockets | [part](https://github.com/anomalyco/blood/blob/v0.0.23/docs/guide/ffi.md): standard input and output | [yes](https://doc.rust-lang.org/rustc/platform-support/wasm32-wasip2.html) | [yes](https://github.com/WebAssembly/wasi-sdk) | [part](https://peps.python.org/pep-0011/) | [no](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/README.md) |
| Without an operating system | [no](ROADMAP.md) | [no](https://github.com/anomalyco/blood/blob/v0.0.23/docs/targets.md) | [yes](https://docs.rust-embedded.org/book/intro/no-std.html) | [yes](https://en.cppreference.com/w/c/language/conformance) | [package](https://micropython.org/): MicroPython | [no](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/README.md) |

### The library

| Feature | Vow | Blood | Rust | C | Python | Rattle |
|---|---|---|---|---|---|---|
| JSON, CSV and TOML | [yes](LIBRARY.md) | [yes](https://github.com/anomalyco/blood/blob/v0.0.23/pkg/README.md) | [package](https://docs.rs/serde_json): serde_json, csv, toml | [package](https://github.com/DaveGamble/cJSON): cJSON and others | [yes](https://docs.python.org/3/library/json.html) | [no](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/GUIDE.md) |
| YAML, XML, Protobuf, MessagePack, CBOR | [no](LIBRARY.md) | [yes](https://github.com/anomalyco/blood/blob/v0.0.23/pkg/README.md) | [package](https://docs.rs/prost): quick-xml, prost, rmp, ciborium | [package](https://github.com/GNOME/libxml2): libxml2, libyaml | [part](https://docs.python.org/3/library/xml.html): XML; packages for the others | [no](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/GUIDE.md) |
| SQL databases | [no](LIBRARY.md) | [yes](https://github.com/anomalyco/blood/blob/v0.0.23/pkg/README.md) | [package](https://docs.rs/sqlx): sqlx, rusqlite | [package](https://www.sqlite.org/cintro.html): SQLite, libpq | [yes](https://docs.python.org/3/library/sqlite3.html): SQLite; packages for the others | [no](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/GUIDE.md) |
| HTTP/1.1 server and client | [yes](IO.md) | [yes](https://github.com/anomalyco/blood/blob/v0.0.23/pkg/README.md) | [package](https://docs.rs/hyper): hyper, axum, reqwest | [package](https://curl.se/libcurl/): libcurl | [yes](https://docs.python.org/3/library/http.html) | [no](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/library/std/README.md): TCP and UDP |
| HTTP/2 and WebSockets | [no](IO.md) | [yes](https://github.com/anomalyco/blood/blob/v0.0.23/pkg/README.md) | [package](https://docs.rs/h2): h2, tungstenite | [package](https://nghttp2.org/): nghttp2, libwebsockets | [package](https://websockets.readthedocs.io/): websockets, h2 | [no](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/library/std/README.md) |
| gRPC and HTTP/3 | [no](IO.md) | [yes](https://github.com/anomalyco/blood/blob/v0.0.23/pkg/README.md): HTTP/3 is marked early | [package](https://docs.rs/tonic): tonic, quinn | [package](https://github.com/ngtcp2/ngtcp2): ngtcp2 | [package](https://grpc.io/docs/languages/python/): grpcio, aioquic | [no](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/library/std/README.md) |
| TLS 1.3 | [yes](TLS.md): own code, not audited | [yes](https://github.com/anomalyco/blood/blob/v0.0.23/pkg/README.md): own code, not audited | [package](https://docs.rs/rustls): rustls, audited | [package](https://docs.openssl.org/): OpenSSL | [yes](https://docs.python.org/3/library/ssl.html): OpenSSL | [no](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/GUIDE.md) |
| The AES and SHA instructions of the processor | [no](ROADMAP.md): SHA-256 is computed with ordinary instructions | [yes](https://github.com/anomalyco/blood/blob/v0.0.23/pkg/tls/README.md) | [package](https://docs.rs/sha2): sha2, aes | [yes](https://clang.llvm.org/docs/LanguageExtensions.html): intrinsics | [yes](https://docs.python.org/3/library/hashlib.html): OpenSSL | [yes](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/GUIDE.md): machine code that is proved |
| zstd, zip and tar | [no](LIBRARY.md): gzip | [yes](https://github.com/anomalyco/blood/blob/v0.0.23/README.md) | [package](https://docs.rs/zstd): zstd, zip, tar | [package](https://facebook.github.io/zstd/): zstd, libarchive | [yes](https://docs.python.org/3/library/zipfile.html) | [part](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/README.md): zlib, proved, as an example |
| Pictures (PNG, JPEG) | [no](LIBRARY.md) | [yes](https://github.com/anomalyco/blood/blob/v0.0.23/README.md) | [package](https://docs.rs/image): image | [package](http://www.libpng.org/pub/png/libpng.html): libpng, stb_image | [package](https://pillow.readthedocs.io/): Pillow | [no](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/GUIDE.md) |
| Sound | [no](LIBRARY.md) | [yes](https://github.com/anomalyco/blood/blob/v0.0.23/pkg/README.md) | [package](https://docs.rs/cpal): cpal, rodio | [package](https://miniaud.io/): miniaudio | [part](https://docs.python.org/3/library/wave.html): WAV files | [no](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/GUIDE.md) |
| Regular expressions in linear time | [yes](LIBRARY.md) | [yes](https://github.com/anomalyco/blood/blob/v0.0.23/pkg/README.md) | [package](https://docs.rs/regex): regex | [package](https://github.com/google/re2): RE2, in C++ | [part](https://docs.python.org/3/library/re.html): `re` can take exponential time | [no](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/GUIDE.md) |
| Unicode: case, characters of several code points, normal forms | [no](ROADMAP.md): a text is bytes | [yes](https://github.com/anomalyco/blood/blob/v0.0.23/docs/guide/traps.md): text is always UTF-8 | [part](https://doc.rust-lang.org/std/primitive.char.html): case; packages for the rest | [package](https://icu.unicode.org/): ICU | [yes](https://docs.python.org/3/library/unicodedata.html) | [part](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/GUIDE.md): case |
| Time zones by name | [no](ROADMAP.md) | [yes](https://github.com/anomalyco/blood/blob/v0.0.23/pkg/README.md) | [package](https://docs.rs/jiff): jiff, chrono-tz | [part](https://en.cppreference.com/w/c/chrono/localtime): that of the machine | [yes](https://docs.python.org/3/library/zoneinfo.html) | [no](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/GUIDE.md) |
| Starting other programs | [no](IO.md) | [yes](https://github.com/anomalyco/blood/blob/v0.0.23/docs/style.md) | [yes](https://doc.rust-lang.org/std/process/struct.Command.html) | [yes](https://pubs.opengroup.org/onlinepubs/9799919799/functions/posix_spawn.html) | [yes](https://docs.python.org/3/library/subprocess.html) | [no](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/GUIDE.md) |
| Computing on the graphics card | [no](ROADMAP.md) | [part](https://github.com/anomalyco/blood/blob/v0.0.23/pkg/README.md): building blocks | [package](https://docs.rs/wgpu): wgpu | [package](https://www.khronos.org/opencl/): OpenCL, CUDA | [package](https://pytorch.org/): PyTorch, CuPy | [no](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/GUIDE.md) |

### Interfaces

| Feature | Vow | Blood | Rust | C | Python | Rattle |
|---|---|---|---|---|---|---|
| Pages in a browser | [yes](UI.md) | [yes](https://github.com/anomalyco/blood/blob/v0.0.23/README.md) | [package](https://leptos.dev/): Leptos, Dioxus | [no](https://emscripten.org/): a canvas, with Emscripten | [package](https://pyscript.net/): PyScript | [no](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/README.md) |
| Native windows | [no](UI.md) | [yes](https://github.com/anomalyco/blood/blob/v0.0.23/pkg/README.md) | [package](https://docs.rs/egui): egui, iced, Slint | [package](https://www.gtk.org/): GTK, Win32 | [yes](https://docs.python.org/3/library/tkinter.html): Tk | [no](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/GUIDE.md) |
| Programs that fill the terminal | [no](IO.md) | [yes](https://github.com/anomalyco/blood/blob/v0.0.23/pkg/README.md) | [package](https://docs.rs/ratatui): Ratatui | [package](https://invisible-island.net/ncurses/): ncurses | [yes](https://docs.python.org/3/library/curses.html) | [no](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/GUIDE.md) |

### Tools

| Feature | Vow | Blood | Rust | C | Python | Rattle |
|---|---|---|---|---|---|---|
| Formatter | [yes](LANGUAGE.md#vow-fmt) | [part](https://github.com/anomalyco/blood/blob/v0.0.23/docs/invariants.md): `blood lint --fix` and `blood rewrite`; no formatter | [yes](https://github.com/rust-lang/rustfmt) | [yes](https://clang.llvm.org/docs/ClangFormat.html) | [package](https://docs.astral.sh/ruff/formatter/): Ruff, Black | [yes](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/README.md) |
| Language server with completion and rename | [yes](EDITORS.md) | [part](https://github.com/anomalyco/blood/blob/v0.0.23/editors/README.md) | [yes](https://rust-analyzer.github.io/) | [yes](https://clangd.llvm.org/) | [package](https://github.com/microsoft/pyright): Pyright | [no](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/README.md) |
| Debugger with lines and variables | [no](ROADMAP.md) | [part](https://github.com/anomalyco/blood/blob/v0.0.23/editors/textmate/README.md) | [yes](https://doc.rust-lang.org/rustc/codegen-options/index.html#debuginfo) | [yes](https://clang.llvm.org/docs/UsersManual.html#controlling-debug-information) | [yes](https://docs.python.org/3/library/pdb.html) | [no](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/GUIDE.md) |
| Profiler | [no](ROADMAP.md): `perf` shows addresses without names | [yes](https://github.com/anomalyco/blood/blob/v0.0.23/docs/compiler-workflow.md) | [package](https://github.com/flamegraph-rs/flamegraph): `perf`, flamegraph | [package](https://perfwiki.github.io/main/): `perf` | [yes](https://docs.python.org/3/library/profile.html) | [part](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/GUIDE.md): function names for `perf` |
| Command for benchmarks | [no](ROADMAP.md) | [yes](https://github.com/anomalyco/blood/blob/v0.0.23/docs/guide/README.md) | [package](https://docs.rs/criterion): criterion | [package](https://github.com/google/benchmark): Google Benchmark | [yes](https://docs.python.org/3/library/timeit.html) | [no](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/README.md) |
| Linter | [no](ROADMAP.md) | [yes](https://github.com/anomalyco/blood/blob/v0.0.23/docs/compiler-workflow.md) | [yes](https://doc.rust-lang.org/clippy/) | [yes](https://clang.llvm.org/extra/clang-tidy/) | [package](https://docs.astral.sh/ruff/): Ruff | [no](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/README.md) |
| Tests with made-up values that shrink | [yes](TESTING.md) | [yes](https://github.com/anomalyco/blood/blob/v0.0.23/README.md) | [package](https://docs.rs/proptest): proptest | [package](https://github.com/silentbicycle/theft): theft | [package](https://hypothesis.readthedocs.io/): Hypothesis | [no](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/GUIDE.md) |
| Tests that try every order of threads | [yes](TESTING.md) | [part](https://github.com/anomalyco/blood/blob/v0.0.23/docs/guide/concurrency.md): a fixed order in tests; every state of a model with `verify` | [package](https://docs.rs/loom): loom | [package](https://github.com/MPI-SWS/genmc): GenMC | [no](https://docs.python.org/3/library/threading.html) | [no](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/THREAT_MODEL.md): proved instead |
| Coverage of tests | [no](ROADMAP.md) | [no](https://github.com/anomalyco/blood/blob/v0.0.23/docs/guide/testing.md) | [yes](https://doc.rust-lang.org/rustc/instrument-coverage.html) | [yes](https://clang.llvm.org/docs/SourceBasedCodeCoverage.html) | [package](https://coverage.readthedocs.io/): coverage.py | [no](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/README.md) |
| Changing a program while it runs | [no](ROADMAP.md) | [yes](https://github.com/anomalyco/blood/blob/v0.0.23/docs/compiler-workflow.md) | [package](https://docs.rs/subsecond): subsecond | [package](https://liveplusplus.tech/): Live++ | [yes](https://docs.python.org/3/library/importlib.html#importlib.reload) | [no](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/GUIDE.md): builds again |
| A place where packages are published and found | [no](LANGUAGE.md#43-packages): packages come from Git or a directory | [no](https://github.com/anomalyco/blood/blob/v0.0.23/docs/guide/packages.md): Git | [yes](https://doc.rust-lang.org/cargo/reference/publishing.html) | [package](https://vcpkg.io/): vcpkg, Conan | [yes](https://pypi.org/) | [no](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/README.md) |
| The compiler explains itself to an agent (guide, errors as data) | [yes](AGENT_SETUP.md) | [yes](https://github.com/anomalyco/blood/blob/v0.0.23/docs/guide/README.md) | [part](https://doc.rust-lang.org/rustc/json.html): errors as data, `rustc --explain` | [part](https://clang.llvm.org/docs/UsersManual.html): errors as data | [no](https://docs.python.org/3/using/cmdline.html) | [part](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/README.md): skills in the repository |
| Installed without a C compiler | [yes](INSTALL.md): one file | [no](https://github.com/anomalyco/blood/blob/v0.0.23/README.md) | [no](https://doc.rust-lang.org/book/ch01-01-installation.html): needs a linker | [no](https://releases.llvm.org/) | [yes](https://www.python.org/downloads/) | [no](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/README.md) |

## Agents

Twelve tasks that a small model gets with the compiler and its guide alone ([bench/agents](../bench/agents/README.md)). In Vow 31 of 31 runs of `claude-haiku-5-5` were right, with 14 turns and 309 thousand tokens read on average (2026-12-25). The same tasks have not been given in the other languages yet, so this says nothing about how Vow compares.

## How it was measured

On an AMD EPYC Processor (with IBPB) with 12 logical processors, Linux 6.8.0, with clang 18.1.3, rustc 1.100.1, Node 22.24.0, Python 3.12.3, blood 0.0.23, ripgrep 14.1.0, jq-1.7, and Vow at commit 2b334d3c59 and 996d9db302.

User-mode cycles and instructions are counted with `perf stat`; of several runs the least counts. [bench/compare/README.md](../bench/compare/README.md) says how to run it, and what is not fair about it yet.
