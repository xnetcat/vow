# The standard library: how far it is

For whoever goes on with the branch. Deleted when everything is done.

**Done** (code, tests in `crates/cli/tests/std/`, run by `crates/cli/tests/stdlib.rs`): deque, heap, set, intset, ordmap,
encoding, url, args, regex, bigint, decimal, csv, log, path, uuid, semver, gzip, calendar; each with its part of `docs/LIBRARY.md`.

**Next**, in this order:
the documents that list what is missing (`README.md`, `docs/LANGUAGE.md`, `docs/AGENT_GUIDE.md`, `docs/ROADMAP.md`, `bench/README.md`); clippy, the whole test suite, the examples.

`crates/cli/tests/std/peer/NAME.{vow,mjs}` compares a module with Node on random and damaged input (`peers!` in the harness).

**How to work on a module without building the compiler again:** copy it to a directory of its own with
`import "NAME.vow"` instead of `import "std/NAME.vow"` for the new modules, and run `vow test` there.

**Decisions**

- `deque` is two vectors and no ring: a ring of linear values needs a tag in every slot (twice the memory).
- `heap.Heap(T, le)` and `ordmap.Map(K, V, le)` have the order in their type.
- base64 and hex are in `std/encoding.vow`. `feat/tls` has only a decoder of base64 for keys in `std/crypto/pem.vow`, whose
  time does not depend on the secret: that one stays there.

- `regex` reads a text from its end with a DFA whose state says which instructions still lead to a match, and then walks
  forward along each match without a wrong turn. So groups cost nothing extra, and all matches together are linear. The
  DFA is made whole by `compile` if it has 128 states at most, else for each search. Tried without gain: blocks of 128 to
  1024 bytes. Left out: looking for a literal first, which is what makes Rust 11 times faster on `mail`.

- `bigint` has digits of 28 bits in an `I32s`: the rows of a product are added up without a carry, in a loop that becomes a
  vector loop. That is as fast as the 64-bit digits of `num-bigint`, so `i64.mul_high` of `feat/tls` would bring little.
  Division works the same way, with digits of the quotient that are only near the right ones and may be negative.

- `gzip` reads eight bytes at a time from a copy of the input with zeros behind it, writes into a buffer with 560 bytes more than
  the limit, and so needs no second, careful loop for the ends. Three-byte matches made executables 5% smaller; the fast
  level looks for four bytes. CRC-32 is Chorba's (shifts only), 3 times faster than eight tables.

**Speed** (cycles of Vow over cycles of Rust 1.100, one run on a busy machine): deque 1.9, heap 0.7, ordmap 1.07, base64 1.96
(crate `base64` 0.22), hex 0.15 (crate `hex`, which goes digit by digit), regex 1.75 (crate `regex`; per expression 1.4 to 3.7, and 11 for `mail`),
bigint against `num-bigint`: product 0.9, of 300000 bits 1.7, quotient 1.2, to text 1.5, from text 1.75, modular power 1.2, gcd 0.5, gzip against `flate2` with `miniz_oxide`: packing 0.67 (as small), unpacking 1.08.

**Problems of the language and the compiler**

- A pattern can leave out a last ghost field only when it is an equation of `i64` or `Bool`
  (`crates/kernel/src/rest.rs:32`): one of a function type, or `Eq(T, ..)`, must be named in every `let` of every
  caller. So `heap.pop` cannot give its proof along, and there are two functions.
- `match d { .. }` on a ghost variable does not carry the facts about `d` into the arm; it takes a `match` whose
  arms are functions of the fact (`deque.len_push_back`), or `eq.cong` for each field (`deque.parts`).
- `vec.swap(.., auto, h)` and the same call with a variable for a proof are different terms: a lemma about a call
  needs `vec.at_irrel` and two more parameters (`heap.swapped_first`).
- A `ref` argument of a generic function must be a variable, a place or a string literal also when its type may be
  copied: `ordmap.get(i64, i64, up, m, 5, 0)` is E2506, and every number needs a `let` first (`crates/cli/tests/std/ordmap.vow`).
- A `fn` over a tree whose nodes hold vectors of nodes has no way to free it: recursion through `vec.at` or `vec.pop` is
  not structural, and with fuel the values that are left when it runs out cannot be dropped. `std/ordmap.vow` keeps its
  nodes in one vector for that reason (which is also faster).
- The length of a string literal is unknown to `auto`: a table in a literal, `Str.byte("..", i)`, needs a test of the
  bounds at run time. And no law gives the length of `Str.push`, `Str.concat` or `text.push_word`, so that the length of
  what an encoder writes is asked once at run time (`encoding.sized`), and `decode(encode(x)) = x` can be proved for a
  digit but not for a text.
- A string literal has no escape for a character by its number (`\u{fffd}` is E0006), only for a byte.
- A `fn` that takes a result apart and builds it again (`let at(j) = f(.., i + 1); At.at(from, end, j)`) is no tail call,
  so that its stack grows with the input: 600 kB of hostile input ended a program for WebAssembly with "Maximum call
  stack size exceeded", and nothing warns of it. The way out is a ghost parameter for the start (`url.up_to_from`).
- `auto` does not open a small predicate that is not recursive (`fn within(i: i64, n: i64) -> Bool { 0 <= i && i <= n }`), so
  the bounds of every function of a kernel are written out in full, again and again.
- `i64.and(a, -61441)` (a mask with a hole) and `i64.shr_u(a, 52)` of an `a` that may be negative tell `auto` nothing about the
  bits: `std/uuid.vow` puts the version between two masks without a hole instead, and that is proved.
